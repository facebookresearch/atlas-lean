/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PenultsOfTak
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sparse snake penults in Impartial Tak

The six smallest boards encode the turns of alternating horizontal teeth. A larger board
repeats a six-row strip and widens the common middle column. The end caps depend on the
residue of the side length modulo six.
-/

namespace MetaMathlibExt
namespace TakSnake

private abbrev Cell (n : ℕ) := Fin n × Fin n

-- The low bit of a row denotes its leftmost square.
private def masks : Fin 6 → List ℕ
  | 0 => [39, 51, 57, 60, 2, 1]
  | 1 => [31, 33, 66, 124, 66, 33, 31]
  | 2 => [192, 160, 159, 163, 197, 249, 5, 3]
  | 3 => [127, 131, 261, 505, 261, 131, 127, 128, 256]
  | 4 => [255, 257, 514, 1020, 514, 257, 255, 257, 514, 1020]
  | 5 => [511, 513, 1026, 2044, 1026, 513, 511, 513, 1026, 2044, 2044]
private def ink (e : Fin 6) (r c : ℕ) : Bool := ((masks e)[r]?.getD 0).testBit c

private def side (e : Fin 6) := 6 + e.val
private def start (e : Fin 6) := if e = 2 then 2 else 0
private def middle (e : Fin 6) := if e = 2 ∨ e = 3 then 3 else 2
private def suffix (a m : ℕ) := (List.range (m - a)).map (a + ·)
private def period (a : ℕ) := [a, a + 1, a + 2, a + 3, a + 2, a + 1]
private def times (k : ℕ) (s : List ℕ) := (List.replicate k s).flatten

private def rows (e : Fin 6) (k : ℕ) :=
  List.range (start e) ++ times k (period (start e)) ++ suffix (start e) (side e)
private def cols (e : Fin 6) (k : ℕ) :=
  List.range (middle e) ++ List.replicate (6 * k) (middle e) ++ suffix (middle e) (side e)

private theorem times_length (k : ℕ) (s : List ℕ) : (times k s).length = k * s.length := by
  induction k with
  | zero => simp [times]
  | succ k ih =>
    change (s ++ times k s).length = _
    rw [List.length_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem dimensions (e : Fin 6) (k : ℕ) :
    (rows e k).length = side e + 6 * k ∧ (cols e k).length = side e + 6 * k := by
  have a : start e ≤ side e := by fin_cases e <;> decide
  have t : middle e ≤ side e := by fin_cases e <;> decide
  simp only [rows, cols, List.length_append, List.length_range, times_length, suffix,
    List.length_map, List.length_replicate, period, List.length_cons, List.length_nil]
  omega

private def label (s : List ℕ) (i : ℕ) : ℕ := s[i]?.getD 0

private def board (e : Fin 6) (k : ℕ) : Finset (Cell (side e + 6 * k)) :=
  Finset.univ.filter fun p => ink e (label (rows e k) p.1.val) (label (cols e k) p.2.val)

private def lineMass (e : Fin 6) (r : ℕ) (cs : List ℕ) : ℕ :=
  (cs.map fun c => (ink e r c).toNat).sum
private def mass (e : Fin 6) (rs cs : List ℕ) : ℕ := (rs.map fun r => lineMass e r cs).sum

private theorem sum_labels (s : List ℕ) (f : ℕ → ℕ) :
    ∑ i : Fin s.length, f (label s i.val) = (s.map f).sum := by
  induction s with
  | nil => simp
  | cons a s ih =>
    change (∑ i : Fin (s.length + 1), f (label (a :: s) i.val)) = _
    rw [Fin.sum_univ_succ]
    simp [label]

private theorem board_card (e : Fin 6) (k : ℕ) :
    (board e k).card = mass e (rows e k) (cols e k) := by
  obtain ⟨hr, hc⟩ := dimensions e k
  have sum' (s : List ℕ) (h : s.length = side e + 6 * k) (f : ℕ → ℕ) :
      ∑ i : Fin (side e + 6 * k), f (label s i.val) = (s.map f).sum := by
    rw [← h]
    exact sum_labels s f
  simp only [board, Finset.card_filter, Fintype.sum_prod_type]
  change (∑ r : Fin (side e + 6 * k), ∑ c : Fin (side e + 6 * k),
    (if ink e (label (rows e k) r.val) (label (cols e k) c.val) then 1 else 0)) = _
  have bv (b : Bool) : (if b then 1 else 0) = b.toNat := by cases b <;> rfl
  calc
    _ = ∑ r : Fin (side e + 6 * k), lineMass e (label (rows e k) r.val) (cols e k) := by
      apply Finset.sum_congr rfl
      intro r _
      simp_rw [bv]
      exact sum' _ hc (fun c => (ink e (label (rows e k) r.val) c).toNat)
    _ = _ := sum' _ hr (fun r => lineMass e r (cols e k))

private theorem mass_append (e : Fin 6) (xs ys cs : List ℕ) :
    mass e (xs ++ ys) cs = mass e xs cs + mass e ys cs := by simp [mass]

private theorem mass_cols (e : Fin 6) (rs xs ys : List ℕ) :
    mass e rs (xs ++ ys) = mass e rs xs + mass e rs ys := by
  induction rs with
  | nil => simp [mass]
  | cons r rs ih =>
    simp only [mass, List.map_cons, List.sum_cons] at ih ⊢
    simp only [lineMass, List.map_append, List.sum_append] at *
    omega

private theorem mass_times (e : Fin 6) (k : ℕ) (rs cs : List ℕ) :
    mass e (times k rs) cs = k * mass e rs cs := by
  induction k with
  | zero => simp [times,mass]
  | succ k ih =>
    change mass e (rs ++ times k rs) cs = _
    rw [mass_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem mass_replicate (e : Fin 6) (rs : List ℕ) (k c : ℕ) :
    mass e rs (List.replicate k c) = k * mass e rs [c] := by
  induction k with
  | zero =>
    induction rs with
    | nil => rfl
    | cons r rs _ => simp [mass, lineMass]
  | succ k ih =>
    change mass e rs ([c] ++ List.replicate k c) = _
    rw [mass_cols, ih, Nat.succ_mul, Nat.add_comm]

-- Each inserted period and each inserted column meet in exactly two teeth.
private theorem card_polynomial (e : Fin 6) (k : ℕ) :
    (board e k).card = mass e (rows e 0) (cols e 0) +
      k * mass e (period (start e)) (cols e 0) +
      (6 * k) * mass e (rows e 0) [middle e] +
      k * (6 * k) * mass e (period (start e)) [middle e] := by
  rw [board_card]
  simp only [rows, cols, mass_append, mass_times, mass_cols, mass_replicate, Nat.mul_zero,
    Nat.zero_mul, Nat.add_zero]
  ring

private theorem label_append (s t : List ℕ) (i : ℕ) :
    label (s ++ t) i = if i < s.length then label s i else label t (i - s.length) := by
  induction s generalizing i with
  | nil => simp [label]
  | cons x xs ih =>
    cases i with
    | zero => simp [label]
    | succ i => simpa [label] using ih i

private theorem label_period (a i : ℕ) (hi : i < 6) :
    label (period a) i = a + min i (6 - i) := by
  interval_cases i <;> simp [period, label]

private theorem label_times (k a i : ℕ) (hi : i < 6 * k) :
    label (times k (period a)) i = a + min (i%6) (6 - i%6) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    change label (period a ++ times k (period a)) i = _
    rw [label_append]
    have hlen : (period a).length = 6 := rfl
    rw [hlen]
    split_ifs with h
    · rw [label_period _ _ h, Nat.mod_eq_of_lt h]
    · rw [ih (i - 6) (by omega)]
      have he : (i - 6)%6 = i%6 := by omega
      rw [he]

private def foldRow (a k i : ℕ) :=
  if i < a then i else if i < a + 6 * k then a + min ((i - a)%6) (6 - (i - a)%6) else i - 6 * k
private def foldCol (t k i : ℕ) := if i < t then i else if i < t + 6 * k then t else i - 6 * k

private theorem label_range (a i : ℕ) (h : i < a) : label (List.range a) i = i := by
  have hh : i < (List.range a).length := by simpa using h
  rw [label, List.getElem?_eq_getElem hh]
  simp

private theorem label_suffix (a m i : ℕ) (h : i < m - a) : label (suffix a m) i = a + i := by
  have hh : i < (suffix a m).length := by simpa [suffix] using h
  rw [label, List.getElem?_eq_getElem hh]
  simp [suffix]

private theorem row_at (e : Fin 6) (k i : ℕ) (hi : i < side e + 6 * k) :
    label (rows e k) i = foldRow (start e) k i := by
  let a := start e
  have ha : a ≤ side e := by fin_cases e <;> decide
  change label (List.range a ++ times k (period a) ++ suffix a (side e)) i = foldRow a k i
  rw [List.append_assoc, label_append]
  simp only [List.length_range]
  by_cases h : i < a
  · rw [ite_eq_left h, label_range _ _ h, foldRow, ite_eq_left h]
  rw [ite_eq_right h, label_append, times_length]
  change (if i - a < k * 6 then _ else _) = _
  by_cases h' : i < a + 6 * k
  · rw [ite_eq_left (by omega), label_times _ _ _ (by omega)]
    simp [foldRow, h, h']
  · rw [ite_eq_right (by omega)]
    have hj : i - a - k * 6 < side e - a := by omega
    change label (suffix a (side e)) (i - a - k * 6) = _
    rw [label_suffix _ _ _ hj]
    simp only [foldRow, ite_eq_right h, ite_eq_right h']
    omega

private theorem col_at (e : Fin 6) (k i : ℕ) (hi : i < side e + 6 * k) :
    label (cols e k) i = foldCol (middle e) k i := by
  let t := middle e
  have ht : t ≤ side e := by fin_cases e <;> decide
  change label (List.range t ++ List.replicate (6 * k) t ++ suffix t (side e)) i = foldCol t k i
  rw [List.append_assoc, label_append]
  simp only [List.length_range]
  by_cases h : i < t
  · rw [ite_eq_left h, label_range _ _ h, foldCol, ite_eq_left h]
  rw [ite_eq_right h, label_append, List.length_replicate]
  by_cases h' : i < t + 6 * k
  · rw [ite_eq_left (by omega)]
    simp [foldCol, h, h', label, show i - t < 6 * k by omega]
  · rw [ite_eq_right (by omega)]
    have hj : i - t - 6 * k < side e - t := by omega
    rw [label_suffix _ _ _ hj]
    simp only [foldCol, ite_eq_right h, ite_eq_right h']
    omega

private abbrev Point := ℕ × ℕ
private def near (p q : Point) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
  (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))
private def crosses (h w : ℕ) (p q : Point) : Prop :=
  (p.2 = 0 ∧ q.2 + 1 = w) ∨ (p.1 = 0 ∧ q.1 + 1 = h)
private abbrev Walk (B : Point → Prop) := Relation.ReflTransGen (fun x y => near x y ∧ B y)
private def road (h w : ℕ) (B : Point → Prop) : Prop :=
  ∃ p, B p ∧ ∃ q, Walk B p q ∧ crosses h w p q
private def coord {n : ℕ} (p : Cell n) : Point := (p.1.val, p.2.val)
private def project (e : Fin 6) (k : ℕ) (p : Point) : Point :=
  (foldRow (start e) k p.1, foldCol (middle e) k p.2)

private theorem fold_unit (a k i : ℕ) :
    foldRow a k (i + 1) ≤ foldRow a k i + 1 ∧ foldRow a k i ≤ foldRow a k (i + 1) + 1 := by
  simp only [foldRow]
  split_ifs <;> omega

private theorem col_unit (t k i : ℕ) :
    foldCol t k (i + 1) ≤ foldCol t k i + 1 ∧ foldCol t k i ≤ foldCol t k (i + 1) + 1 := by
  unfold foldCol; split_ifs <;> omega

private theorem row_lt (a m k i : ℕ) (ha : a + 3 < m) (hi : i < m + 6 * k) : foldRow a k i < m := by
  unfold foldRow; split_ifs <;> omega

private theorem col_lt (t m k i : ℕ) (ht : t < m) (hi : i < m + 6 * k) : foldCol t k i < m := by
  unfold foldCol; split_ifs <;> omega

private theorem project_step (e : Fin 6) (k : ℕ) {x y : Point} (h : near x y) :
    project e k x = project e k y ∨ near (project e k x) (project e k y) := by
  rcases x with ⟨r,c⟩
  rcases y with ⟨s,d⟩
  simp only [near, project, Prod.mk.injEq] at *
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rcases h with rfl | h
    · have := col_unit (middle e) k c
      omega
    · subst c
      have := col_unit (middle e) k d
      omega
  · rcases h with rfl | h
    · have := fold_unit (start e) k r
      omega
    · subst r
      have := fold_unit (start e) k s
      omega

private def tile (e : Fin 6) (p : Point) : Prop :=
  p.1 < side e ∧ p.2 < side e ∧ ink e p.1 p.2

private theorem proj_mem (e : Fin 6) (k : ℕ) (p : Cell (side e + 6 * k)) (hp : p ∈ board e k) :
    tile e (project e k (coord p)) := by
  have ha : start e + 3 < side e := by fin_cases e <;> decide
  have ht : middle e < side e := by fin_cases e <;> decide
  have hr := p.1.isLt
  have hc := p.2.isLt
  have hm := (Finset.mem_filter.mp hp).2
  change ink e (label (rows e k) p.1.val) (label (cols e k) p.2.val) = true at hm
  rw [row_at _ _ _ hr, col_at _ _ _ hc] at hm
  exact ⟨row_lt _ _ _ _ ha hr, col_lt _ _ _ _ ht hc, hm⟩

private theorem proj_road (e : Fin 6) (k : ℕ) (p : Cell (side e + 6 * k))
    (hrd : takHasRoad (insert p (board e k))) :
    road (side e) (side e) (fun x => x = project e k (coord p) ∨ tile e x) := by
  let f (x : Cell (side e + 6 * k)) := project e k (coord x)
  let B (x : Point) := x = f p ∨ tile e x
  have hm {x} (h : x ∈ insert p (board e k)) : B (f x) := by
    rcases Finset.mem_insert.mp h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (proj_mem e k x h)
  obtain ⟨x, hx, y, w, he⟩ := hrd
  refine ⟨f x, hm hx, f y, ?_, ?_⟩
  · change Walk B (f x) (f y)
    clear he
    induction w with
    | refl => exact .refl
    | @tail u v _ uv ih =>
      have h : near (coord u) (coord v) := by
        simpa only [near, coord, takAdjacent, Fin.ext_iff] using uv.1
      rcases project_step e k h with he | hs
      · change f u = f v at he
        exact he ▸ ih
      · exact ih.tail ⟨hs, hm uv.2⟩
  · have ha : start e + 3 < side e := by fin_cases e <;> decide
    have ht : middle e < side e := by fin_cases e <;> decide
    rcases he with he | he
    · left
      change foldCol (middle e) k x.2.val = 0 ∧ foldCol (middle e) k y.2.val + 1 = side e
      unfold foldCol; split_ifs <;> omega
    · right
      change foldRow (start e) k x.1.val = 0 ∧ foldRow (start e) k y.1.val + 1 = side e
      unfold foldRow; split_ifs <;> omega

-- A horizontal or vertical segment may be traversed in either direction.
private theorem segment {B : Point → Prop} (f : ℕ → Point)
    (step : ∀ i, near (f i) (f (i + 1)) ∧ near (f (i + 1)) (f i)) (i j : ℕ)
    (full : ∀ u, min i j ≤ u → u ≤ max i j → B (f u)) : Walk B (f i) (f j) := by
  have up (x y : ℕ) (h : x ≤ y) (mem : ∀ t, x ≤ t → t ≤ y → B (f t)) :
      Walk B (f x) (f y) ∧ Walk B (f y) (f x) := by
    induction y, h using Nat.le_induction with
    | base => exact ⟨.refl, .refl⟩
    | succ y h ih =>
      obtain ⟨w, v⟩ := ih (fun t l u => mem t l (by omega))
      exact ⟨w.tail ⟨(step y).1, mem _ (by omega) le_rfl⟩,
        (Relation.ReflTransGen.single ⟨(step y).2, mem y h (by omega)⟩).trans v⟩
  by_cases h : i ≤ j
  · exact (up i j h (by simpa [min_eq_left h, max_eq_right h] using full)).1
  · have h' : j ≤ i := by omega
    exact (up j i h' (by simpa [min_eq_right h', max_eq_left h'] using full)).2

-- Each small coordinate represents a nonempty interval of original coordinates.
private structure Axis (big small : ℕ) where
  index : ℕ → ℕ
  anchor : ℕ → ℕ
  mono : Monotone index
  rightInv : ∀ i, i < small → index (anchor i) = i
  inside : ∀ i, i < small → anchor i < big
  first : index 0 = 0
  last : index (big - 1) = small - 1

private def contract {h w n : ℕ} (r : Axis n h) (c : Axis n w) (p : Point) : Point :=
  (r.index p.1,c.index p.2)
private def anchor {h w n : ℕ} (r : Axis n h) (c : Axis n w) (p : Point) : Point :=
  (r.anchor p.1,c.anchor p.2)

private theorem between_index {n m : ℕ} (a : Axis n m) {x y z : ℕ}
    (hlo : min x y ≤ z) (hhi : z ≤ max x y)
    (hadj : a.index x ≤ a.index y + 1 ∧ a.index y ≤ a.index x + 1) :
    a.index z = a.index x ∨ a.index z = a.index y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h] at hlo
    rw [max_eq_right h] at hhi
    have := a.mono hlo
    have := a.mono hhi
    omega
  · rw [min_eq_right h] at hlo
    rw [max_eq_left h] at hhi
    have := a.mono hlo
    have := a.mono hhi
    omega

private theorem stretch_horiz {n h w : ℕ} (r : Axis n h) (c : Axis n w)
    {B : Point → Prop} {T : Point → Prop}
    (cover : ∀ p : Point, p.1 < n → p.2 < n → B (contract r c p) → T p)
    {i j l : ℕ} (hi : i < n) (hj : j < n) (hl : l < n)
    (hjl : c.index j ≤ c.index l + 1 ∧ c.index l ≤ c.index j + 1)
    (bj : B (r.index i,c.index j)) (bl : B (r.index i,c.index l)) :
    Walk T (i,j) (i,l) := by
  refine segment (fun t => (i,t)) (fun t => ⟨Or.inl ⟨rfl, Or.inl rfl⟩,
    Or.inl ⟨rfl, Or.inr rfl⟩⟩) _ _ ?_
  intro t ht hu
  apply cover (i,t) hi (by change t < n; omega)
  rcases between_index c ht hu hjl with e | e <;> simp only [contract, e] <;> assumption

private theorem stretch_vert {n h w : ℕ} (r : Axis n h) (c : Axis n w)
    {B : Point → Prop} {T : Point → Prop}
    (cover : ∀ p : Point, p.1 < n → p.2 < n → B (contract r c p) → T p)
    {i j l : ℕ} (hi : i < n) (hj : j < n) (hl : l < n)
    (hjl : r.index j ≤ r.index l + 1 ∧ r.index l ≤ r.index j + 1)
    (bj : B (r.index j,c.index i)) (bl : B (r.index l,c.index i)) :
    Walk T (j,i) (l,i) := by
  refine segment (fun t => (t,i)) (fun t => ⟨Or.inr ⟨rfl, Or.inl rfl⟩,
    Or.inr ⟨rfl, Or.inr rfl⟩⟩) _ _ ?_
  intro t ht hu
  apply cover (t,i) (by change t < n; omega) hi
  rcases between_index r ht hu hjl with e | e <;> simp only [contract, e] <;> assumption

private theorem stretch_road {n h w : ℕ} (hn : 0 < n) (r : Axis n h) (c : Axis n w)
    {B T : Point → Prop} (bounded : ∀ p, B p → p.1 < h ∧ p.2 < w)
    (cover : ∀ p : Point, p.1 < n → p.2 < n → B (contract r c p) → T p)
    (win : road h w B) : road n n T := by
  obtain ⟨x,hx,y,path,ends⟩ := win
  have lift {z} (v : Walk B x z) : B z ∧ Walk T (anchor r c x) (anchor r c z) := by
    induction v with
    | refl => exact ⟨hx,.refl⟩
    | @tail p q _ st ih =>
      obtain ⟨hp,v⟩ := ih
      obtain ⟨pr,pc⟩ := bounded _ hp
      obtain ⟨qr,qc⟩ := bounded _ st.2
      refine ⟨st.2,v.trans ?_⟩
      rcases p with ⟨i,j⟩; rcases q with ⟨l,t⟩
      rcases st.1 with ⟨e,adj⟩ | ⟨e,adj⟩
      · change i = l at e; subst l
        apply stretch_horiz r c cover (r.inside _ pr) (c.inside _ pc) (c.inside _ qc)
        · rw [c.rightInv _ pc, c.rightInv _ qc]; omega
        · simpa only [r.rightInv _ pr,c.rightInv _ pc] using hp
        · simpa only [r.rightInv _ pr,c.rightInv _ qc] using st.2
      · change j = t at e; subst t
        apply stretch_vert r c cover (c.inside _ pc) (r.inside _ pr) (r.inside _ qr)
        · rw [r.rightInv _ pr, r.rightInv _ qr]; omega
        · simpa only [r.rightInv _ pr,c.rightInv _ pc] using hp
        · simpa only [r.rightInv _ qr,c.rightInv _ pc] using st.2
  obtain ⟨hy,path'⟩ := lift path
  obtain ⟨xr,xc⟩ := bounded _ hx
  obtain ⟨yr,yc⟩ := bounded _ hy
  have last : n - 1 < n := by omega
  rcases ends with ⟨le,ri⟩ | ⟨top,bottom⟩
  · have he₁ : c.index 0 = x.2 := c.first.trans le.symm
    have he₂ : c.index (n - 1) = y.2 := c.last.trans (by omega)
    have h₁ : B (r.index (r.anchor x.1),c.index 0) := by simpa [he₁, r.rightInv _ xr] using hx
    have h₂ : B (r.index (r.anchor y.1),c.index (n - 1)) := by simpa [he₂,r.rightInv _ yr] using hy
    refine ⟨(r.anchor x.1,0),cover _ (r.inside _ xr) hn h₁,(r.anchor y.1,n - 1),?_,
      Or.inl ⟨rfl,by omega⟩⟩
    refine (stretch_horiz r c cover (r.inside _ xr) hn (c.inside _ xc) ?_ h₁ ?_).trans
      (path'.trans (stretch_horiz r c cover (r.inside _ yr) (c.inside _ yc) last ?_ ?_ h₂))
    all_goals simp only [he₁, he₂, r.rightInv _ xr, r.rightInv _ yr, c.rightInv _ xc,
      c.rightInv _ yc]; first | assumption | omega
  · have he₁ : r.index 0 = x.1 := r.first.trans top.symm
    have he₂ : r.index (n - 1) = y.1 := r.last.trans (by omega)
    have h₁ : B (r.index 0,c.index (c.anchor x.2)) := by simpa [he₁, c.rightInv _ xc] using hx
    have h₂ : B (r.index (n - 1),c.index (c.anchor y.2)) := by simpa [he₂,c.rightInv _ yc] using hy
    refine ⟨(0,c.anchor x.2),cover _ hn (c.inside _ xc) h₁,(n - 1,c.anchor y.2),?_,
      Or.inr ⟨rfl,by omega⟩⟩
    refine (stretch_vert r c cover (c.inside _ xc) hn (r.inside _ xr) ?_ h₁ ?_).trans
      (path'.trans (stretch_vert r c cover (c.inside _ yc) (r.inside _ yr) last ?_ ?_ h₂))
    all_goals simp only [he₁, he₂, c.rightInv _ xc, c.rightInv _ yc, r.rightInv _ xr,
      r.rightInv _ yr]; first | assumption | omega

private inductive Slice where
  | fixed (coordinate : ℕ)
  | strip
  deriving DecidableEq
private def flag (x : ℕ) := if x = 0 then 0 else 1

-- Insert runs of lengths u,v immediately before a,b. On an inserted run use
-- its first coordinate in the destination; otherwise retain the original label.
private def indexIn (a b u v s t i : ℕ) : ℕ :=
  if i < a then i else if i < a + u then a else if i < b + u then i - u + s
  else if i < b + u + v then b + s else i - u - v + s + t

private def slice (a b u v i : ℕ) : Slice :=
  if i < a then .fixed i else if i < a + u then .strip else if i < b + u then .fixed (i - u)
  else if i < b + u + v then .strip else .fixed (i - u - v)

private theorem flag_spec (u : ℕ) : (u = 0 ∧ flag u = 0) ∨ (0 < u ∧ flag u = 1) := by
  by_cases h : u = 0 <;> simp [h, flag, Nat.pos_of_ne_zero] at *

private def gridAxis (m a b u v : ℕ) (hm : 0 < m) (hab : a < b) (hb : b ≤ m) :
    Axis (m + u + v) (m + flag u + flag v) where
  index := indexIn a b u v (flag u) (flag v)
  anchor := indexIn a b (flag u) (flag v) u v
  mono := by
    intro x y h
    have hu := flag_spec u; have hv := flag_spec v
    simp only [indexIn]; split_ifs <;> omega
  rightInv := by
    intro i hi
    have hu := flag_spec u; have hv := flag_spec v
    simp only [indexIn]; split_ifs <;> omega
  inside := by
    intro i hi
    have hu := flag_spec u; have hv := flag_spec v
    simp only [indexIn]; split_ifs <;> omega
  first := by
    have hu := flag_spec u; have hv := flag_spec v
    simp only [indexIn]; split_ifs <;> omega
  last := by
    have hu := flag_spec u; have hv := flag_spec v
    simp only [indexIn]; split_ifs <;> omega

private theorem slice_index (a b u v i : ℕ) (hab : a < b) :
    slice a b (flag u) (flag v) (indexIn a b u v (flag u) (flag v) i) = slice a b u v i := by
  have hu := flag_spec u; have hv := flag_spec v
  simp only [slice, indexIn]; split_ifs <;> first | rfl | (congr 1; omega)

private theorem fixed_fiber {a b u v i x : ℕ} (hab : a < b)
    (h : slice a b (flag u) (flag v) (indexIn a b u v (flag u) (flag v) i) = .fixed x) :
    indexIn a b (flag u) (flag v) u v (indexIn a b u v (flag u) (flag v) i) = i := by
  rw [slice_index _ _ _ _ _ hab] at h
  have hu := flag_spec u; have hv := flag_spec v
  simp only [slice, indexIn] at *; split_ifs at * <;> simp_all <;> omega
private def rowsAt (e : Fin 6) (s : Bool) := side e + if s then 6 else 0
private def limit (e : Fin 6) (s : Bool) := start e + (if s then 9 else 3) + 1
private def rowInk (e : Fin 6) (s : Bool) (x : Slice) (c : ℕ) : Bool :=
  match x with
  | .fixed r => ink e (foldRow (start e) (if s then 1 else 0) r) c
  | .strip => (List.range 4).all (fun i => ink e (start e + i) c)
private def lowerInk (e : Fin 6) (s : Bool) (u v l r : ℕ) (p : Point) : Bool :=
  let x := slice (start e) (limit e s) u v p.1
  let y := slice (middle e) (middle e + 1) l r p.2
  rowInk e s x (match y with | .fixed j => j | .strip => middle e)

private theorem lower_col (t l r j : ℕ) (k : ℕ) (h : l + r = 6 * k) :
    (match slice t (t + 1) l r j with | .fixed c => c | .strip => t) = foldCol t k j := by
  have mid (lo : t ≤ j) (hi : j ≤ t + 6 * k) : foldCol t k j = t := by
    unfold foldCol; split_ifs <;> omega
  by_cases h₀ : j < t
  · simp [slice, foldCol, h₀]
  by_cases h₁ : j < t + l
  · rw [slice, ite_eq_right h₀, ite_eq_left h₁, mid (by omega) (by omega)]
  by_cases h₂ : j < t + 1 + l
  · rw [slice, ite_eq_right h₀, ite_eq_right h₁, ite_eq_left h₂, mid (by omega) (by omega)]
    change j - l = t
    omega
  by_cases h₃ : j < t + 1 + l + r
  · rw [slice, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right h₂, ite_eq_left h₃,
      mid (by omega) (by omega)]
  · rw [slice, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃,
      foldCol, ite_eq_right h₀, ite_eq_right (show ¬ j < t + 6 * k by omega)]
    change j - l - r = j - 6 * k
    omega

private theorem lower_row (a u v i : ℕ) (s : Bool) (k : ℕ)
    (hk : k = (if s then 1 else 0) + u + v) (hs : s = false → u = 0 ∧ v = 0) :
    match slice a (a + (if s then 9 else 3) + 1) (6 * u) (6 * v) i with
    | .fixed j => foldRow a (if s then 1 else 0) j = foldRow a k i
    | .strip => a ≤ foldRow a k i ∧ foldRow a k i ≤ a + 3 := by
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] at * <;>
    unfold slice <;> split_ifs <;> dsimp only <;> unfold foldRow <;> split_ifs <;> omega

private theorem lower_spec (e : Fin 6) (s : Bool) (k u v l r : ℕ) (p : Point)
    (hk : k = (if s then 1 else 0) + u + v) (hs : s = false → u = 0 ∧ v = 0)
    (hlr : l + r = 6 * k) :
    lowerInk e s (flag (6 * u)) (flag (6 * v)) (flag l) (flag r)
      (indexIn (start e) (limit e s) (6 * u) (6 * v) (flag (6 * u)) (flag (6 * v)) p.1,
       indexIn (middle e) (middle e + 1) l r (flag l) (flag r) p.2) →
    ink e (foldRow (start e) k p.1) (foldCol (middle e) k p.2) := by
  have hab : start e < limit e s := by cases s <;> simp [limit] <;> omega
  simp only [lowerInk, slice_index _ _ _ _ _ hab, slice_index _ _ _ _ _ (Nat.lt_succ_self _),
    lower_col _ _ _ _ _ hlr]
  have h := lower_row (start e) u v p.1 s k hk hs
  change (match slice (start e) (limit e s) (6 * u) (6 * v) p.1 with
    | .fixed j => _ | .strip => _) at h
  cases eq : slice (start e) (limit e s) (6 * u) (6 * v) p.1 with
  | fixed j => simp only [eq] at h; simp [rowInk,h]
  | strip =>
    simp only [eq] at h
    intro hh
    obtain ⟨lo,hi⟩ := h
    let d := foldRow (start e) k p.1 - start e
    have hd : d < 4 := by dsimp [d]; omega
    have he : start e + d = foldRow (start e) k p.1 := by dsimp [d]; omega
    exact he ▸ (List.all_eq_true.mp hh d (List.mem_range.mpr hd))

-- Compute candidate cuts, replies and paths on a 16-column padded bitboard. Only the
-- independent edge-by-edge checks below are used as evidence about grid connectivity.
private def bitIndex (p : Point) := 16 * p.1 + p.2
private def bit (p : Point) := 2 ^ bitIndex p
private def mask (h w : ℕ) (f : Point → Bool) : ℕ :=
  (List.range h).foldl (fun z i => (List.range w).foldl
    (fun t j => if f (i,j) then t ||| bit (i,j) else t) z) 0
private def nbr (z : ℕ) := (z <<< 1) ||| (z >>> 1) ||| (z <<< 16) ||| (z >>> 16)
private def nbrs (p : Point) : List Point :=
  [(p.1 - 1,p.2),(p.1 + 1,p.2),(p.1,p.2 - 1),(p.1,p.2 + 1)]
private theorem mem_nbrs {p q : Point} (h : near p q) : q ∈ nbrs p := by
  rcases p with ⟨i,j⟩; rcases q with ⟨s,t⟩
  simp only [nbrs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  simp only [near] at h
  omega

private instance nearDec (a b : Point) : Decidable (near a b) := by unfold near; infer_instance
private instance crossDec (h w : ℕ) (a b : Point) : Decidable (crosses h w a b) := by
  unfold crosses; infer_instance

private def edge (h w : ℕ) (vertical far : Bool) (p : Point) : Bool :=
  if vertical then (if far then p.1 + 1 == h else p.1 == 0)
  else (if far then p.2 + 1 == w else p.2 == 0)

private def layers (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | k + 1, x => let y := x ||| nbr (B &&& x)
              if x == y then [x] else x :: layers B k y
private def allCells (h w : ℕ) (f : Point → Bool) : Bool :=
  (List.range h).all fun i => (List.range w).all fun j => f (i,j)

private theorem cells_checked {h w : ℕ} {f : Point → Bool} (v : allCells h w f)
    (p : Point) (hp : p.1 < h ∧ p.2 < w) : f p :=
  List.all_eq_true.mp (List.all_eq_true.mp v p.1 (List.mem_range.mpr hp.1)) p.2
    (List.mem_range.mpr hp.2)

private def safeDir (h w : ℕ) (B : Point → Bool) (v : Bool) : Bool :=
  let z := ((layers (mask h w B) (h * w) (mask h w (edge h w v false))).getLast? ).getD 0
  let inside := fun p => z.testBit (bitIndex p)
  allCells h w fun p => !B p ||
    ((!edge h w v false p || inside p) && (!inside p || (!edge h w v true p &&
      (nbrs p).all fun q => !(q.1 < h && q.2 < w && B q) || inside q)))

private theorem safeDir_sound {h w : ℕ} {B : Point → Bool} {v : Bool}
    (hs : safeDir h w B v) {x y : Point} (hx : x.1 < h ∧ x.2 < w ∧ B x)
    (walk : Walk (fun p => p.1 < h ∧ p.2 < w ∧ B p) x y) (he : edge h w v false x) :
    ¬ edge h w v true y := by
  unfold safeDir at hs
  let inside := fun p : Point => (((layers (mask h w B) (h * w)
    (mask h w (edge h w v false))).getLast?).getD 0).testBit (bitIndex p)
  have law (p : Point) (hp : p.1 < h ∧ p.2 < w ∧ B p) :
      (edge h w v false p = true → inside p = true) ∧ (inside p = true →
      edge h w v true p = false ∧ ∀ q ∈ nbrs p, q.1 < h → q.2 < w → B q = true →
        inside q = true) := by
    have hh := cells_checked hs p ⟨hp.1,hp.2.1⟩
    change (!B p || ((!edge h w v false p || inside p) && (!inside p ||
      (!edge h w v true p && (nbrs p).all fun q => !(q.1 < h && q.2 < w && B q) ||
        inside q)))) = true at hh
    simp only [hp.2.2,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hh
    refine ⟨fun h => by simpa [h] using hh.1, fun h => ?_⟩
    have h' := hh.2
    simp only [h, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h'
    refine ⟨h'.1, fun q hq hr hc hb => ?_⟩
    simpa [hr,hc,hb] using List.all_eq_true.mp h'.2 q hq
  have reach {z} (wz : Walk (fun p => p.1 < h ∧ p.2 < w ∧ B p) x z) :
      (z.1 < h ∧ z.2 < w ∧ B z) ∧ inside z = true := by
    induction wz with
    | refl => exact ⟨hx,(law x hx).1 he⟩
    | @tail p q _ st ih =>
      exact ⟨st.2, ((law p ih.1).2 ih.2).2 q (mem_nbrs st.1) st.2.1 st.2.2.1 st.2.2.2⟩
  obtain ⟨hy,hI⟩ := reach walk
  have hy' := ((law y hy).2 hI).1
  simp [hy']

-- Recover one descending-distance path from a proposed reply back to an edge.
private def trace (B : ℕ) : List ℕ → Point → List Point
  | [], p => [p]
  | s :: ss, p =>
    if s.testBit (bitIndex p) then trace B ss p else
      match (nbrs p).find? (fun q => (B &&& s).testBit (bitIndex q)) with
      | none => [p]
      | some q => p :: trace B ss q

private def checkSteps (B : Point → Bool) (p : Point) : List Point → Bool
  | [] => true
  | q :: qs => decide (near p q) && B q && checkSteps B q qs

private theorem steps_sound {B : Point → Bool} (p : Point) (ps : List Point)
    (h : checkSteps B p ps) : Walk (fun t => B t = true) p (ps.getLastD p) := by
  induction ps generalizing p with
  | nil => exact .refl
  | cons q qs ih =>
    simp only [checkSteps,Bool.and_eq_true,decide_eq_true_eq] at h
    have last : (q :: qs).getLastD p = qs.getLastD q := by cases qs <;> rfl
    rw [last]
    exact (Relation.ReflTransGen.single ⟨h.1.1,h.1.2⟩).trans (ih _ h.2)
private def checkPath (h w : ℕ) (B : Point → Bool) : List Point → Bool
  | [] => false
  | p :: ps => B p && checkSteps B p ps && decide (crosses h w p (ps.getLastD p))

private theorem path_sound {h w : ℕ} {B : Point → Bool} {ps : List Point}
    (v : checkPath h w B ps) : road h w (fun p => B p = true) := by
  cases ps with
  | nil => contradiction
  | cons p ps =>
    simp only [checkPath, Bool.and_eq_true, decide_eq_true_eq] at v
    exact ⟨p,v.1.1,_,steps_sound _ _ v.1.2,v.2⟩

private def witness (h w : ℕ) (bm allow : ℕ) (p : Point) (v : Bool) : Point × List Point :=
  let b := bm ||| bit p
  let lo := (layers b (h * w) (mask h w (edge h w v false))).reverse
  let hi := (layers b (h * w) (mask h w (edge h w v true))).reverse
  let possible := ((lo.headD 0 &&& hi.headD 0 &&& allow) ^^^ b) &&&
    (lo.headD 0 &&& hi.headD 0 &&& allow)
  let j := Nat.log2 (possible &&& (possible ^^^ (possible - 1)))
  let q := (j/16,j%16)
  (q,(trace b lo.tail q).reverse ++ (trace b hi.tail q).tail)
private def fixed : Slice → Bool | .fixed _ => true | .strip => false
private def candidate (a b u v i : ℕ) : Bool :=
  match slice a b u v i with
  | .fixed j => (u == 0 || a ≤ j) && (v == 0 || j < b)
  | .strip => false
private def freeCell (e : Fin 6) (s : Bool) (u v l r : ℕ) (p : Point) : Bool :=
  fixed (slice (start e) (limit e s) u v p.1) && fixed (slice (middle e) (middle e + 1) l r p.2)
private def marked (e : Fin 6) (s : Bool) (u v l r : ℕ) (p : Point) : Bool :=
  candidate (start e) (limit e s) u v p.1 && candidate (middle e) (middle e + 1) l r p.2
private def present (h w : ℕ) (inked : Point → Bool) (p q x : Point) : Bool :=
  x.1 < h && x.2 < w && (inked x || x == p || x == q)
private def verifies (h w : ℕ) (b free : Point → Bool) (p : Point) (z : Point × List Point) :=
  let q := z.1
  q.1 < h && q.2 < w && free q && !(b q) && q != p &&
    checkPath h w (present h w b p q) z.2
private def lowerCheck (e : Fin 6) (s : Bool) (u v l r : ℕ) : Bool :=
  let h := rowsAt e s + u + v
  let w := side e + l + r
  let b := lowerInk e s u v l r
  let free := freeCell e s u v l r
  let bm := mask h w b
  let allow := mask h w free
  allCells h w fun p => b p || !marked e s u v l r p || [false,true].any fun d =>
    verifies h w b free p (witness h w bm allow p d)
private def upperCheck (e : Fin 6) : Bool :=
  allCells (side e) (side e) fun p => [false,true].all fun d =>
    safeDir (side e) (side e) (fun x => ink e x.1 x.2 || x == p) d

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
-- The kernel checks the cuts for every one-cell insertion in the six seeds.
private theorem checked_upper (e : Fin 6) : upperCheck e = true := by
  fin_cases e <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
-- The kernel checks the path witnesses for all bounded strip templates.
private theorem checked_lower (e : Fin 6) (s u v l r : Bool)
    (small : s = false → u = false ∧ v = false ∧ l = false ∧ r = false) :
    lowerCheck e s u.toNat v.toNat l.toNat r.toNat = true := by
  cases s with
  | false => obtain ⟨rfl,rfl,rfl,rfl⟩ := small rfl; fin_cases e <;> decide +kernel
  | true =>
    clear small
    fin_cases e <;> cases u <;> cases v <;> cases l <;> cases r <;> decide +kernel

private theorem no_road (e : Fin 6) (k : ℕ) (p : Cell (side e + 6 * k)) :
    ¬ takHasRoad (insert p (board e k)) := by
  intro h
  let m := side e
  let z := project e k (coord p)
  have ha : start e + 3 < m := by fin_cases e <;> decide
  have ht : middle e < m := by fin_cases e <;> decide
  have hz : z.1 < m ∧ z.2 < m :=
    ⟨row_lt _ _ _ _ ha p.1.isLt, col_lt _ _ _ _ ht p.2.isLt⟩
  obtain ⟨x,hx,y,w,ends⟩ := proj_road e k p h
  let B (t : Point) := ink e t.1 t.2 || t == z
  have mem {t : Point} (h : t = z ∨ tile e t) : t.1 < m ∧ t.2 < m ∧ B t = true := by
    rcases h with rfl | ⟨hr,hc,h⟩
    · exact ⟨hz.1,hz.2,by simp [B]⟩
    · exact ⟨hr,hc,by simp [B,h]⟩
  have cert := cells_checked (checked_upper e) z hz
  have walk : Walk (fun t => t.1 < m ∧ t.2 < m ∧ B t = true) x y :=
    w.mono (fun _ _ h => ⟨h.1,mem h.2⟩) _ _
  rcases ends with ⟨a,b⟩ | ⟨a,b⟩
  · have hs := List.all_eq_true.mp cert false (by simp)
    exact safeDir_sound hs (mem hx) walk (by simp [edge,a]) (by simp [edge,b])
  · have hs := List.all_eq_true.mp cert true (by simp)
    exact safeDir_sound hs (mem hx) walk (by simp [edge,a]) (by simp [edge,b])

private theorem lower_reply (e : Fin 6) (s u v l r : Bool)
    (hs : s = false → u = false ∧ v = false ∧ l = false ∧ r = false) (p : Point)
    (hr : p.1 < rowsAt e s + u.toNat + v.toNat) (hc : p.2 < side e + l.toNat + r.toNat)
    (hm : marked e s u.toNat v.toNat l.toNat r.toNat p)
    (he : lowerInk e s u.toNat v.toNat l.toNat r.toNat p = false) :
    let h := rowsAt e s + u.toNat + v.toNat
    let w := side e + l.toNat + r.toNat
    let b := lowerInk e s u.toNat v.toNat l.toNat r.toNat
    ∃ q : Point, q.1 < h ∧ q.2 < w ∧ freeCell e s u.toNat v.toNat l.toNat r.toNat q ∧
      road h w (fun t => present h w b p q t = true) := by
  have cert := checked_lower e s u v l r hs
  unfold lowerCheck at cert
  dsimp only at cert
  have ok := cells_checked cert p ⟨hr,hc⟩
  simp only [he,hm,Bool.not_true,Bool.false_or,List.any_eq_true] at ok
  obtain ⟨d,_,hd⟩ := ok
  unfold verifies at hd
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hd
  exact ⟨_,hd.1.1.1.1.1,hd.1.1.1.1.2,hd.1.1.1.2,path_sound hd.2⟩

private def asBool (u : ℕ) : Bool := decide (0 < u)
private theorem bool_flag (u : ℕ) : (asBool u).toNat = flag u := by
  by_cases hu : u = 0 <;> simp [asBool,flag,hu,Nat.pos_of_ne_zero]

private theorem choose_row (e : Fin 6) (k i : ℕ) :
    ∃ (s : Bool) (u v : ℕ), k = (if s then 1 else 0) + u + v ∧
      (s = false → u = 0 ∧ v = 0) ∧
      candidate (start e) (limit e s) (flag (6 * u)) (flag (6 * v))
        (indexIn (start e) (limit e s) (6 * u) (6 * v) (flag (6 * u)) (flag (6 * v)) i) := by
  cases k with
  | zero =>
    refine ⟨false,0,0,rfl,fun _ => ⟨rfl,rfl⟩,?_⟩
    simp only [candidate,flag, slice,indexIn]; split_ifs <;> simp_all <;> omega
  | succ k =>
    let u := min k ((i - start e)/6)
    let v := k - u
    refine ⟨true,u,v,by dsimp [u,v]; omega,by simp,?_⟩
    have h : start e < limit e true := by simp [limit]; omega
    unfold candidate
    rw [slice_index _ _ _ _ _ h]
    simp only [slice, limit, ite_true, flag,u,v]
    split_ifs <;> simp_all <;> omega

private theorem choose_col (t k j : ℕ) :
    ∃ l r : ℕ, l + r = 6 * k ∧ candidate t (t + 1) (flag l) (flag r)
      (indexIn t (t + 1) l r (flag l) (flag r) j) := by
  let l := min (6 * k) (j - t)
  let r := 6 * k - l
  refine ⟨l,r,by dsimp [l,r]; omega,?_⟩
  unfold candidate
  rw [slice_index _ _ _ _ _ (Nat.lt_succ_self _)]
  simp only [slice,flag,l,r]
  split_ifs <;> simp_all <;> omega

private theorem marked_fixed (a b u v i : ℕ) (h : candidate a b u v i) :
    ∃ x, slice a b u v i = .fixed x := by
  unfold candidate at h
  split at h <;> simp_all

private theorem road_fin {n : ℕ} {S : Finset (Cell n)}
    (h : road n n (fun p => ∃ x ∈ S, coord x = p)) : takHasRoad S := by
  obtain ⟨_,⟨x,hx,rfl⟩,y,w,ends⟩ := h
  have lift {p} (v : Walk (fun p => ∃ z ∈ S, coord z = p) (coord x) p) :
      ∃ z ∈ S, coord z = p ∧ Relation.ReflTransGen (fun u q => takAdjacent u q ∧ q ∈ S) x z := by
    induction v with
    | refl => exact ⟨x,hx,rfl,.refl⟩
    | @tail p q _ st ih =>
      obtain ⟨t,_,rfl,path⟩ := ih
      obtain ⟨z,hz,rfl⟩ := st.2
      exact ⟨z,hz,rfl,path.tail ⟨by simpa only [near,coord,takAdjacent,Fin.ext_iff] using st.1,hz⟩⟩
  obtain ⟨z,_,rfl,path⟩ := lift w
  exact ⟨x,hx,z,path,ends⟩

private def resize {n m n' : ℕ} (a : Axis n m) (h : n = n') : Axis n' m where
  index := a.index
  anchor := a.anchor
  mono := a.mono
  rightInv := a.rightInv
  inside := fun i hi => h ▸ a.inside i hi
  first := a.first
  last := h ▸ a.last

private theorem index_bound {n m : ℕ} (a : Axis n m) (hm : 0 < m) {i : ℕ} (hi : i < n) :
    a.index i < m := by
  have x := a.mono (show i ≤ n - 1 by omega)
  rw [a.last] at x
  omega

private theorem fixed_anchor {a b u v i : ℕ} (h : a < b)
    (hf : fixed (slice a b (flag u) (flag v) (indexIn a b u v (flag u) (flag v) i))) :
    indexIn a b (flag u) (flag v) u v (indexIn a b u v (flag u) (flag v) i) = i := by
  cases he : slice a b (flag u) (flag v) (indexIn a b u v (flag u) (flag v) i) with
  | fixed x => exact fixed_fiber h he
  | strip => simp [he,fixed] at hf

private theorem wins_reply (e : Fin 6) (k : ℕ) (p : Cell (side e + 6 * k)) (hp : p ∉ board e k) :
    ∃ q, takHasRoad (insert q (insert p (board e k))) := by
  let n := side e + 6 * k
  obtain ⟨s,u,v,hk,hs,hmr⟩ := choose_row e k p.1.val
  obtain ⟨l,r,hlr,hmc⟩ := choose_col (middle e) k p.2.val
  have a : start e < limit e s := by cases s <;> simp [limit] <;> omega
  have b : limit e s ≤ rowsAt e s := by fin_cases e <;> cases s <;> decide
  have t : middle e + 1 ≤ side e := by fin_cases e <;> decide
  have mpos : 0 < side e := by simp [side]
  have rowsPos : 0 < rowsAt e s := by dsimp [rowsAt]; omega
  let A := resize (gridAxis (rowsAt e s) (start e) (limit e s) (6 * u) (6 * v) rowsPos a b)
    (show rowsAt e s + 6 * u + 6 * v = n by cases s <;> simp_all [rowsAt, n]; omega)
  let C := resize (gridAxis (side e) (middle e) (middle e + 1) l r mpos (Nat.lt_succ_self _) t)
    (show side e + l + r = n by dsimp [n]; omega)
  let h := rowsAt e s + flag (6 * u) + flag (6 * v)
  let w := side e + flag l + flag r
  let z := contract A C (coord p)
  let B := lowerInk e s (flag (6 * u)) (flag (6 * v)) (flag l) (flag r)
  let free := freeCell e s (flag (6 * u)) (flag (6 * v)) (flag l) (flag r)
  have bound : z.1 < h ∧ z.2 < w :=
    ⟨index_bound A (by omega) p.1.isLt, index_bound C (by omega) p.2.isLt⟩
  have base {x : Cell n} (hx : B (contract A C (coord x))) : x ∈ board e k := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change ink e (label (rows e k) x.1.val) (label (cols e k) x.2.val) = true
    rw [row_at _ _ _ x.1.isLt, col_at _ _ _ x.2.isLt]
    exact lower_spec e s k u v l r (coord x) hk hs hlr hx
  have mark : marked e s (flag (6 * u)) (flag (6 * v)) (flag l) (flag r) z :=
    by
      unfold marked
      rw [Bool.and_eq_true]
      exact ⟨hmr, hmc⟩
  have pem : B z = false := by
    cases eq : B z <;> simp_all [show B z = true → False from fun h => hp (base h)]
  have small (hs' : s = false) : asBool (6 * u) = false ∧ asBool (6 * v) = false ∧
      asBool l = false ∧ asBool r = false := by
    obtain ⟨hu,hv⟩ := hs hs'
    have hk' : k = 0 := by simp [hu,hv,hs'] at hk; omega
    have hl : l = 0 := by omega
    have hr : r = 0 := by omega
    simp [hu,hv,hl,hr,asBool]
  have rep := lower_reply e s (asBool (6 * u)) (asBool (6 * v)) (asBool l) (asBool r) small z
  simp only [bool_flag] at rep
  obtain ⟨q,qr,qc,qf,win⟩ := rep bound.1 bound.2 mark pem
  let y : Cell n := (⟨A.anchor q.1,A.inside _ qr⟩,⟨C.anchor q.2,C.inside _ qc⟩)
  have recover (x : Point) (hf : free (contract A C x)) : anchor A C (contract A C x) = x := by
    change (fixed _ && fixed _) = true at hf
    simp only [Bool.and_eq_true] at hf
    obtain ⟨i,j⟩ := hf
    exact Prod.ext (fixed_anchor a i) (fixed_anchor (Nat.lt_succ_self _) j)
  have pf : free z := by
    obtain ⟨_,er⟩ := marked_fixed _ _ _ _ _ hmr
    obtain ⟨_,ec⟩ := marked_fixed _ _ _ _ _ hmc
    change (fixed _ && fixed _) = true
    change slice _ _ _ _ z.1 = _ at er
    change slice _ _ _ _ z.2 = _ at ec
    rw [er,ec]; rfl
  let T := insert y (insert p (board e k))
  refine ⟨y,road_fin (stretch_road (by dsimp [n]; omega) A C
    (B := fun x => present h w B z q x = true)
    (T := fun x => ∃ t ∈ T, coord t = x) ?_ ?_ win)⟩
  · intro x hx
    simp only [present,Bool.and_eq_true,decide_eq_true_eq] at hx
    exact hx.1
  · rintro ⟨i,j⟩ hi hj hx
    let x : Cell n := (⟨i,hi⟩,⟨j,hj⟩)
    refine ⟨x,?_,rfl⟩
    simp only [present,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hx
    rcases hx.2 with (hb | ep) | eq
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (base (x := x) hb))
    · have e₁ := recover (coord x) (ep ▸ pf)
      have e₂ := recover (coord p) pf
      rw [show contract A C (coord x) = z from ep] at e₁
      have eqp : x = p := Prod.ext (Fin.ext (congrArg Prod.fst (e₁.symm.trans e₂)))
        (Fin.ext (congrArg Prod.snd (e₁.symm.trans e₂)))
      exact eqp ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    · have e₁ := recover (coord x) (eq ▸ qf)
      rw [show contract A C (coord x) = q from eq] at e₁
      have eqy : x = y := Prod.ext (Fin.ext (congrArg Prod.fst e₁.symm))
        (Fin.ext (congrArg Prod.snd e₁.symm))
      exact eqy ▸ Finset.mem_insert_self ..

private theorem penult (e : Fin 6) (k : ℕ) : placementPenult takHasRoad (board e k) := by
  let n := side e + 6 * k
  let z : Fin n := ⟨0,by dsimp [n,side]; omega⟩
  have no (p : Cell n) {S : Finset (Cell n)} (h : S ⊆ insert p (board e k)) :
      ¬ placementTerminal takHasRoad S := by
    intro he
    apply no_road e k p
    rcases he with ⟨a,ha,b,w,ends⟩ | rfl
    · exact ⟨a,h ha,b,w.mono (fun _ _ s => ⟨s.1,h s.2⟩) _ _,ends⟩
    · exact takHasRoad_of_full_row z (fun c => h (Finset.mem_univ (z,c)))
  refine ⟨no (z,z) (Finset.subset_insert ..),fun p hp => ⟨no p (Finset.Subset.refl _),?_⟩⟩
  obtain ⟨q,hq⟩ := wins_reply e k p hp
  refine ⟨q,fun h => ?_,Or.inl hq⟩
  rw [Finset.insert_eq_of_mem h] at hq
  exact no_road e k p hq

end TakSnake

/-- **Impartial Tak penults with about $n^2/3$ tokens.** Impartial Tak is the placement game on
the $n \times n$ board whose play ends once the tokens contain a road. For every $n \ge 6$ there
is an Impartial Tak penult $S$ on the $n \times n$ board whose number of tokens $|S|$ satisfies
$3|S| + 8 = n^2 + 4n$ if $n \equiv 1$ or $4 \pmod 6$, $3|S| + 12 = n^2 + 4n$ if
$n \equiv 2$ or $3 \pmod 6$, $3|S| + 16 = n^2 + 6n$ if $n \equiv 5 \pmod 6$, and
$3|S| + 18 = n^2 + 6n$ if $n \equiv 0 \pmod 6$.

That is, $|S|$ is $n^2/3 + 4n/3 - 8/3$, $n^2/3 + 4n/3 - 4$, $n^2/3 + 2n - 16/3$ and
$n^2/3 + 2n - 6$ in the four cases.

Source: Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda, *The
Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, INTEGERS 25 (2025),
Article G1, Proposition 7 (`integers-2025-G1-prop-7`). -/
public theorem impartialTak_exists_snake_penult {n : ℕ} (hn : 6 ≤ n) :
    ∃ S : Finset (Fin n × Fin n), placementPenult takHasRoad S ∧
      (n % 6 = 1 ∨ n % 6 = 4 → 3 * S.card + 8 = n ^ 2 + 4 * n) ∧
      (n % 6 = 2 ∨ n % 6 = 3 → 3 * S.card + 12 = n ^ 2 + 4 * n) ∧
      (n % 6 = 5 → 3 * S.card + 16 = n ^ 2 + 6 * n) ∧
      (n % 6 = 0 → 3 * S.card + 18 = n ^ 2 + 6 * n) := by
  let e : Fin 6 := ⟨n % 6, Nat.mod_lt _ (by decide)⟩
  let k := n / 6 - 1
  have hdiv := Nat.mod_add_div n 6
  have hn' : n = TakSnake.side e + 6*k := by dsimp [TakSnake.side, e, k]; omega
  suffices h : ∀ (d : Fin 6) (j : ℕ), ∃ S : Finset (Fin (TakSnake.side d + 6*j) ×
      Fin (TakSnake.side d + 6*j)), placementPenult takHasRoad S ∧
      (d.val = 1 ∨ d.val = 4 → 3*S.card + 8 =
        (TakSnake.side d + 6*j)^2 + 4*(TakSnake.side d + 6*j)) ∧
      (d.val = 2 ∨ d.val = 3 → 3*S.card + 12 =
        (TakSnake.side d + 6*j)^2 + 4*(TakSnake.side d + 6*j)) ∧
      (d.val = 5 → 3*S.card + 16 = (TakSnake.side d + 6*j)^2 + 6*(TakSnake.side d + 6*j)) ∧
      (d.val = 0 → 3*S.card + 18 = (TakSnake.side d + 6*j)^2 + 6*(TakSnake.side d + 6*j)) by
    generalize he : n % 6 = r
    have hv : r = e.val := he.symm
    rw [hv, hn']
    exact h e k
  intro d j
  refine ⟨TakSnake.board d j, TakSnake.penult d j, ?_⟩
  rw [TakSnake.card_polynomial]
  have coeff : ∀ d : Fin 6,
      (TakSnake.mass d (TakSnake.rows d 0) (TakSnake.cols d 0),
       TakSnake.mass d (TakSnake.period (TakSnake.start d)) (TakSnake.cols d 0),
       TakSnake.mass d (TakSnake.rows d 0) [TakSnake.middle d],
       TakSnake.mass d (TakSnake.period (TakSnake.start d)) [TakSnake.middle d]) =
      ([(18,24,2,2),(23,18,3,2),(28,28,2,2),(35,26,3,2),(44,24,4,2),(57,26,5,2)]
        : List (ℕ × ℕ × ℕ × ℕ))[d.val]?.getD (0,0,0,0) := by decide +kernel
  have hd := coeff d
  clear coeff
  fin_cases d <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Prod.mk.injEq] at hd <;>
    obtain ⟨a,b,c,f⟩ := hd <;> rw [a,b,c,f] <;> norm_num [TakSnake.side] <;> ring

end MetaMathlibExt
