/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.PositionalColoredCompositions
import all MathlibExt.Combinatorics.Enumerative.PositionalColoredCompositionAvoidTwo
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Sigma

/-!
# Even colored compositions and pattern avoidance

An avoider is a direct sum of singleton blocks and nontrivial rotations of increasing
intervals. Its unique first block is read from the first value and the position of zero.
-/

namespace MetaMathlibExt
namespace ColoredSeparable

private structure Avoid (f : ℕ → ℕ) : Prop where
  no321 : ∀ a b c, a < b → b < c → f c < f b → f b < f a → False
  no2413 : ∀ a b c d, a < b → b < c → c < d → f c < f a → f a < f d → f d < f b → False
  no3142 : ∀ a b c d, a < b → b < c → c < d → f b < f d → f d < f a → f a < f c → False

-- Extending a finite permutation by the identity avoids casts at each recursive split.
private structure Word (n : ℕ) where
  val : ℕ → ℕ
  bij : Function.Bijective val
  fixed : ∀ i, n ≤ i → val i = i
  avoid : Avoid val

private theorem Word.lt {n : ℕ} (w : Word n) {i : ℕ} (hi : i < n) : w.val i < n := by
  by_contra! h
  have he := w.bij.1 (w.fixed _ h)
  omega

private theorem Word.ext {n : ℕ} {v w : Word n} (h : ∀ i, v.val i = w.val i) : v = w := by
  cases v; cases w; congr; exact funext h

private instance (n : ℕ) : Finite (Word n) := by
  apply Finite.of_injective (fun w : Word n => fun i : Fin n => (⟨w.val i, w.lt i.isLt⟩ : Fin n))
  intro w v h
  apply Word.ext
  intro i
  by_cases hi : i < n
  · exact congrArg Fin.val (congrFun h ⟨i, hi⟩)
  · rw [v.fixed i (by omega), w.fixed i (by omega)]

-- If f(z) = 0, the prefix before z is increasing by 321-avoidance. A gap in this
-- increasing run would put the missing value after zero and produce a 2413.
private theorem before_zero {f : ℕ → ℕ} (hb : Function.Bijective f) (ha : Avoid f)
    {z : ℕ} (hz : f z = 0) : ∀ i < z, f i = f 0 + i := by
  have pos (i : ℕ) (hi : i < z) : 0 < f i := by
    by_contra! h
    exact hi.ne (hb.1 (by omega))
  have inc {i j : ℕ} (hij : i < j) (hj : j < z) : f i < f j := by
    have ne := hb.1.ne hij.ne
    by_contra! h
    exact ha.no321 i j z hij hj (by have := pos j hj; omega) (by omega)
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro h
    have hinc := inc (Nat.lt_succ_self i) h
    have hot := ih (by omega)
    change f (i + 1) = f 0 + (i + 1)
    change f i < f (i + 1) at hinc
    by_contra! bad
    obtain ⟨r, hr⟩ := hb.2 (f i + 1)
    have gap : f r < f (i + 1) := by omega
    have hzr : z < r := by
      by_contra! hle
      rcases lt_or_eq_of_le hle with hlt | rfl
      · rcases lt_trichotomy r i with hr' | rfl | hr'
        · have := inc hr' (by omega); omega
        · omega
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr') with he | he
          · exact (lt_irrefl _ (he ▸ gap : f r < f r)).elim
          · exact (not_lt_of_ge (inc he hlt).le gap).elim
      · omega
    exact ha.no2413 i (i + 1) z r (by omega) h hzr (by have := pos i (by omega); omega)
      (by omega) gap

-- All values below the first one occur in increasing order just after zero. A high
-- value interrupting this second run would lie in a 3142 pattern.
private theorem after_zero {f : ℕ → ℕ} (hb : Function.Bijective f) (ha : Avoid f)
    {z : ℕ} (hz : f z = 0) (hu : 0 < f 0) : ∀ j < f 0, f (z + j) = j := by
  have hzpos : 0 < z := Nat.pos_of_ne_zero (fun e => hu.ne' (e ▸ hz))
  have pre := before_zero hb ha hz
  intro j
  induction j with
  | zero => simp [hz]
  | succ j ih =>
    intro h
    have prev := ih (by omega)
    obtain ⟨r, hr⟩ := hb.2 (j + 1)
    have hrz : z ≤ r := by
      by_contra! hlt
      have := pre r hlt
      omega
    have hbefore : z + j < r := by
      rcases lt_trichotomy r (z + j) with lt | eq | gt
      · exact (ha.no321 0 r (z + j) (by omega) lt (by omega) (by omega)).elim
      · rw [eq, prev] at hr
        omega
      · exact gt
    let i := z + j + 1
    by_cases hi : r = i
    · simpa [hi, i, Nat.add_assoc] using hr
    have hir : i < r := by dsimp [i] at *; omega
    have h0i : 0 < i := by dsimp [i]; omega
    have hi0 := hb.1.ne h0i.ne
    have hiprev : f (z + j) ≠ f i := hb.1.ne (Nat.lt_succ_self (z + j)).ne
    have hir' := hb.1.ne hir.ne
    exfalso
    rcases lt_or_gt_of_ne (Ne.symm hi0) with low | high
    · by_cases hlow : f i < j
      · exact ha.no321 0 (z + j) i (by omega) (by dsimp [i]; omega) (by omega) (by omega)
      · exact ha.no321 0 i r h0i hir (by omega) low
    · exact ha.no3142 0 z i r hzpos (by dsimp [i]; omega) hir (by omega) (by omega) high

-- Prepend the interval [0,z+u), written [u,u+z) followed by [0,u).
private def join (z u : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < z then u + i else if i < z + u then i - z else z + u + f (i - (z + u))

private theorem join_left {z u i : ℕ} (f : ℕ → ℕ) (hi : i < z + u) :
    join z u f i < z + u := by unfold join; split_ifs <;> omega

private theorem join_right (z u : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    join z u f (z + u + i) = z + u + f i := by
  simp [join, Nat.not_lt_of_ge (by omega : z ≤ z + u + i)]

private theorem join_bij (z u : ℕ) {f : ℕ → ℕ} (hf : Function.Bijective f) :
    Function.Bijective (join z u f) := by
  constructor
  · intro i j h
    unfold join at h
    split_ifs at h <;> first | omega | (have := hf.1 (Nat.add_left_cancel h); omega)
  · intro j
    by_cases h : j < u
    · exact ⟨z + j, by simp [join, h]⟩
    by_cases h' : j < z + u
    · exact ⟨j - u, by rw [join, ite_eq_left (by omega)]; omega⟩
    obtain ⟨i, hi⟩ := hf.2 (j - (z + u))
    exact ⟨z + u + i, by rw [join_right, hi]; omega⟩

private theorem join_avoid (z u : ℕ) {f : ℕ → ℕ} (h : Avoid f) : Avoid (join z u f) := by
  let g := join z u f
  have right {i : ℕ} (hi : z + u ≤ i) : g i = z + u + f (i - (z + u)) := by
    simp [g, join, show ¬ i < z by omega, Nat.not_lt.mpr hi]
  have cross {i j : ℕ} (hi : i < z + u) (hj : z + u ≤ j) : g i < g j := by
    have : g i < z + u := join_left f hi
    rw [right hj]; omega
  have inv {i j : ℕ} (hij : i < j) (hj : j < z + u) (hji : g j < g i) : i < z ∧ z ≤ j := by
    dsimp [g, join] at hji
    split_ifs at hji <;> omega
  change Avoid g
  constructor
  · intro a b c hab hbc hcb hba
    by_cases hc : c < z + u
    · have := inv hbc hc hcb; have := inv hab (by omega) hba; omega
    · by_cases hb : b < z + u
      · exact (cross hb (by omega)).asymm hcb
      by_cases ha : a < z + u
      · exact (cross ha (by omega)).asymm hba
      rw [right (by omega), right (by omega)] at hcb hba
      exact h.no321 _ _ _ (by omega) (by omega) (Nat.lt_of_add_lt_add_left hcb)
        (Nat.lt_of_add_lt_add_left hba)
  · intro a b c d hab hbc hcd hca had hdb
    by_cases hd : d < z + u
    · obtain ⟨haz, _⟩ := inv (hab.trans hbc) (by omega) hca
      obtain ⟨_, hzd⟩ := inv (hbc.trans hcd) hd hdb
      simp [g, join, haz, Nat.not_lt.mpr hzd, hd] at had
      omega
    · by_cases hb : b < z + u
      · exact (cross hb (by omega)).asymm hdb
      by_cases ha : a < z + u
      · exact (cross ha (by omega)).asymm hca
      rw [right (by omega), right (by omega)] at hca had hdb
      exact h.no2413 _ _ _ _ (by omega) (by omega) (by omega) (Nat.lt_of_add_lt_add_left hca)
        (Nat.lt_of_add_lt_add_left had) (Nat.lt_of_add_lt_add_left hdb)
  · intro a b c d hab hbc hcd hbd hda hac
    by_cases hd : d < z + u
    · have := inv hab (by omega) (hbd.trans hda); have := inv hcd hd (hda.trans hac); omega
    · by_cases ha : a < z + u
      · exact (cross ha (by omega)).asymm hda
      rw [right (by omega), right (by omega)] at hbd hda hac
      exact h.no3142 _ _ _ _ (by omega) (by omega) (by omega) (Nat.lt_of_add_lt_add_left hbd)
        (Nat.lt_of_add_lt_add_left hda) (Nat.lt_of_add_lt_add_left hac)

-- The color specifies where the two increasing runs meet. A singleton has one color;
-- every larger block rotates by at least one position and by less than its length.
private def colors (r : ℕ) := if r = 0 then 1 else r

private def shift {r : ℕ} (c : Fin (colors r)) := if r = 0 then 0 else c.val + 1

private theorem shift_le {r : ℕ} (c : Fin (colors r)) : shift c ≤ r := by
  have := c.isLt
  unfold shift colors at *
  split_ifs at * <;> omega

private theorem shift_inj {r : ℕ} {c d : Fin (colors r)} (h : shift c = shift d) : c = d := by
  apply Fin.ext
  have hc := c.isLt; have hd := d.isLt
  unfold shift colors at *
  split_ifs at * <;> omega

private abbrev Pieces (n : ℕ) := Σ r : Fin (n + 1), Fin (colors r.val) × Word (n - r.val)

private def assemble {n : ℕ} (p : Pieces n) : Word (n + 1) :=
  let r := p.1.val
  let u := shift p.2.1
  let z := r + 1 - u
  let v := p.2.2
  { val := join z u v.val
    bij := join_bij z u v.bij
    avoid := join_avoid z u v.avoid
    fixed := by
      intro i hi
      have hr : r < n + 1 := p.1.isLt
      have hu : u ≤ r := shift_le _
      have hb : z + u = r + 1 := by dsimp [z]; omega
      rw [join, ite_eq_right (by omega), ite_eq_right (by omega), v.fixed _ (by omega)]
      omega }

private theorem assemble_first {n : ℕ} (p : Pieces n) : (assemble p).val 0 = shift p.2.1 := by
  have hu := shift_le p.2.1
  change join _ _ _ 0 = _
  rw [join, ite_eq_left (by omega), Nat.add_zero]

private theorem assemble_zero {n : ℕ} (p : Pieces n) (h : shift p.2.1 ≠ 0) :
    (assemble p).val (p.1.val + 1 - shift p.2.1) = 0 := by
  change join _ _ _ _ = 0
  rw [join, ite_eq_right (lt_irrefl _), ite_eq_left (by omega), Nat.sub_self]

private theorem assemble_tail {n : ℕ} (p : Pieces n) (i : ℕ) :
    (assemble p).val (p.1.val + 1 + i) = p.1.val + 1 + p.2.2.val i := by
  have hu := shift_le p.2.1
  have h := join_right (p.1.val + 1 - shift p.2.1) (shift p.2.1) p.2.2.val i
  rwa [show p.1.val + 1 - shift p.2.1 + shift p.2.1 = p.1.val + 1 by omega] at h

private theorem assemble_injective (n : ℕ) : Function.Injective (assemble (n := n)) := by
  rintro ⟨r, c, v⟩ ⟨s, d, w⟩ he
  let p : Pieces n := ⟨r, c, v⟩
  let q : Pieces n := ⟨s, d, w⟩
  change assemble p = assemble q at he
  have hu : shift c = shift d := (assemble_first p).symm.trans
    ((congrArg (fun a : Word (n + 1) => a.val 0) he).trans (assemble_first q))
  have hrs : r = s := by
    apply Fin.ext
    by_cases hc : shift c = 0
    · have hd : shift d = 0 := hu.symm.trans hc
      simp [shift] at hc hd
      omega
    · have h₁ := assemble_zero p hc
      have h₂ := assemble_zero q (by change shift d ≠ 0; omega)
      rw [he] at h₁
      have hz := (assemble q).bij.1 (h₁.trans h₂.symm)
      change r.val + 1 - shift c = s.val + 1 - shift d at hz
      have := shift_le c; have := shift_le d; omega
  subst s
  obtain rfl := shift_inj hu
  have hvw : v = w := Word.ext fun i => by
    have h₁ := assemble_tail p i
    have h₂ := assemble_tail q i
    rw [he] at h₁
    exact Nat.add_left_cancel (h₁.symm.trans h₂)
  subst w
  rfl

-- Remove a prefix that permutes the first b values and shift the remaining values down by b.
private def suffix {n : ℕ} (w : Word n) (b : ℕ)
    (small : ∀ i < b, w.val i < b) (large : ∀ i, b ≤ i → b ≤ w.val i) : Word (n - b) where
  val i := w.val (b + i) - b
  bij := by
    constructor
    · intro i j he
      have hi := large (b + i) (by omega)
      have hj := large (b + j) (by omega)
      have := w.bij.1 (show w.val (b + i) = w.val (b + j) by dsimp at he; omega)
      omega
    · intro y
      obtain ⟨j, hj⟩ := w.bij.2 (b + y)
      have hb : b ≤ j := by by_contra! h; have := small j h; omega
      exact ⟨j - b, by dsimp only; rw [Nat.add_sub_of_le hb, hj]; omega⟩
  fixed i hi := by rw [w.fixed (b + i) (by omega)]; omega
  avoid := by
    constructor
    · intro a c d hac hcd hdc hca
      exact w.avoid.no321 (b+a) (b+c) (b+d) (by omega) (by omega) (by omega) (by omega)
    · intro a c d e hac hcd hde hda hae hec
      exact w.avoid.no2413 (b+a) (b+c) (b+d) (b+e) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
    · intro a c d e hac hcd hde hce hea had
      exact w.avoid.no3142 (b+a) (b+c) (b+d) (b+e) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)

private theorem cast_val {m n : ℕ} (h : m = n) (v : Word m) : (h ▸ v : Word n).val = v.val := by
  cases h; rfl

-- Assemble the remainder once the initial block has been identified pointwise.
private theorem of_prefix {n : ℕ} (w : Word (n + 1)) (r : Fin (n + 1)) (c : Fin (colors r.val))
    (pre : ∀ i < r.val + 1, w.val i = join (r.val + 1 - shift c) (shift c) id i) :
    ∃ p : Pieces n, assemble p = w := by
  let b := r.val + 1
  let u := shift c
  let z := b - u
  have hu : u ≤ r.val := shift_le c
  have hzu : z + u = b := by dsimp [z, b]; omega
  have small (i : ℕ) (hi : i < b) : w.val i < b := by
    rw [pre i hi, ← hzu]
    exact join_left id (hzu ▸ hi)
  have large (i : ℕ) (hi : b ≤ i) : b ≤ w.val i := by
    by_contra! h
    obtain ⟨j, hj⟩ := (join_bij z u Function.bijective_id).2 (w.val i)
    have hjb : j < b := by
      by_contra! hjb
      rw [join, ite_eq_right (by omega), ite_eq_right (by omega)] at hj
      omega
    have same := w.bij.1 ((pre j hjb).trans hj)
    omega
  let v := suffix w b small large
  have hsize : n + 1 - b = n - r.val := by dsimp [b]; omega
  let v' : Word (n - r.val) := hsize ▸ v
  have hv (i : ℕ) : v'.val i = w.val (b + i) - b := by
    change (hsize ▸ v : Word (n - r.val)).val i = v.val i
    exact congrFun (cast_val hsize v) i
  let p : Pieces n := ⟨r, c, v'⟩
  refine ⟨p, Word.ext fun i => ?_⟩
  by_cases h : i < b
  · rw [pre i h]
    change join z u v'.val i = join z u id i
    unfold join
    split_ifs <;> first | rfl | omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    have hh := assemble_tail p j
    change (assemble p).val (b + j) = b + v'.val j at hh
    rw [hh, hv, Nat.add_sub_of_le (large _ (by omega))]

private theorem assemble_surjective (n : ℕ) : Function.Surjective (assemble (n := n)) := by
  intro w
  by_cases hfirst : w.val 0 = 0
  · let r : Fin (n + 1) := 0
    let c : Fin (colors r.val) := ⟨0, by simp [r, colors]⟩
    apply of_prefix w r c
    intro i hi
    have hi0 : i = 0 := by simpa [r] using hi
    subst i
    simp [r, shift, join, hfirst]
  obtain ⟨z, hz⟩ := w.bij.2 0
  let u := w.val 0
  have hu : 0 < u := Nat.pos_of_ne_zero hfirst
  have hzpos : 0 < z := Nat.pos_of_ne_zero fun e => hfirst (e ▸ hz)
  have hzn : z < n + 1 := by
    by_contra! h
    have := w.fixed z h
    omega
  have pre := before_zero w.bij w.avoid hz
  have post := after_zero w.bij w.avoid hz hu
  have last := pre (z - 1) (by omega)
  have upper := w.lt (show z - 1 < n + 1 by omega)
  change w.val (z - 1) = u + (z - 1) at last
  let r : Fin (n + 1) := ⟨z + u - 1, by omega⟩
  have hr : r.val = z + u - 1 := rfl
  have hr0 : r.val ≠ 0 := by omega
  let c : Fin (colors r.val) := ⟨u - 1, by simp [colors, hr0]; omega⟩
  have hshift : shift c = u := by simp [shift, hr0, c]; omega
  apply of_prefix w r c
  intro i hi
  rw [hshift, show r.val + 1 - u = z by omega, join]
  split_ifs with hl ht
  · exact pre i hl
  · simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt hl)] using post (i - z) (by omega)
  · omega

private abbrev Good (n : ℕ) := {σ : Equiv.Perm (Fin n) //
  (¬ ∃ a b c : Fin n, a < b ∧ b < c ∧ σ c < σ b ∧ σ b < σ a) ∧
  (¬ ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧ σ c < σ a ∧ σ a < σ d ∧ σ d < σ b) ∧
  (¬ ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧ σ b < σ d ∧ σ d < σ a ∧ σ a < σ c)}

private def extend {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) :=
  if hi : i < n then (σ ⟨i, hi⟩).val else i

private theorem extend_at {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    extend σ i.val = (σ i).val := by simp [extend, i.isLt]

private theorem extend_bij {n : ℕ} (σ : Equiv.Perm (Fin n)) : Function.Bijective (extend σ) := by
  have inv (e : Equiv.Perm (Fin n)) (i : ℕ) : extend e.symm (extend e i) = i := by
    by_cases hi : i < n
    · let j : Fin n := ⟨i, hi⟩
      change extend e.symm (extend e j.val) = j.val
      rw [extend_at, extend_at, e.symm_apply_apply]
    · simp [extend, hi]
  exact ⟨Function.LeftInverse.injective (inv σ), fun j => ⟨extend σ.symm j, inv σ.symm j⟩⟩

private def toWord {n : ℕ} (p : Good n) : Word n where
  val := extend p.val
  bij := extend_bij p.val
  fixed i hi := dite_eq_right (by omega)
  avoid := by
    have bound (i j : ℕ) (hij : i < j) (hj : n ≤ j) : extend p.val i < extend p.val j := by
      simp only [extend, dite_eq_right (by omega : ¬ j < n)]
      split_ifs with hi
      · exact (p.val ⟨i, hi⟩).isLt.trans_le hj
      · exact hij
    constructor
    · intro a b c hab hbc hcb hba
      by_cases hc : c < n
      · exact p.property.1 ⟨⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, hc⟩, hab, hbc,
          by simpa [extend, hc, show b < n by omega] using hcb,
          by simpa [extend, show b < n by omega, show a < n by omega] using hba⟩
      · exact (bound b c hbc (by omega)).asymm hcb
    · intro a b c d hab hbc hcd hca had hdb
      by_cases hd : d < n
      · have ha : a < n := by omega
        have hb : b < n := by omega
        have hc : c < n := by omega
        exact p.property.2.1 ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, hab, hbc, hcd,
          by simpa [extend, ha, hc] using hca, by simpa [extend, ha, hd] using had,
          by simpa [extend, hd, hb] using hdb⟩
      · exact (bound b d (by omega) (by omega)).asymm hdb
    · intro a b c d hab hbc hcd hbd hda hac
      by_cases hd : d < n
      · have ha : a < n := by omega
        have hb : b < n := by omega
        have hc : c < n := by omega
        exact p.property.2.2 ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, hab, hbc, hcd,
          by simpa [extend, hb, hd] using hbd, by simpa [extend, hd, ha] using hda,
          by simpa [extend, ha, hc] using hac⟩
      · exact (bound a d (by omega) (by omega)).asymm hda

private theorem equiv_word (n : ℕ) : Nat.card (Good n) = Nat.card (Word n) := by
  apply Nat.card_congr (Equiv.ofBijective toWord ?_)
  constructor
  · intro p q h
    apply Subtype.ext
    ext i
    have := congrArg (fun w : Word n => w.val i.val) h
    simpa [toWord, extend_at] using this
  · intro w
    let f (i : Fin n) : Fin n := ⟨w.val i.val, w.lt i.isLt⟩
    have hf : Function.Bijective f := by
      refine ⟨fun _ _ he => Fin.ext (w.bij.1 (congrArg Fin.val he)), fun j => ?_⟩
      obtain ⟨i, hi⟩ := w.bij.2 j.val
      have hin : i < n := by by_contra! h; have := w.fixed i h; have := j.isLt; omega
      exact ⟨⟨i, hin⟩, Fin.ext hi⟩
    let e := Equiv.ofBijective f hf
    let good : Good n := ⟨e, fun ⟨a,b,c,ha,hb,hc,hd⟩ =>
      w.avoid.no321 a b c ha hb hc hd, fun ⟨a,b,c,d,ha,hb,hc,hd,he,hf⟩ =>
      w.avoid.no2413 a b c d ha hb hc hd he hf, fun ⟨a,b,c,d,ha,hb,hc,hd,he,hf⟩ =>
      w.avoid.no3142 a b c d ha hb hc hd he hf⟩
    refine ⟨good, Word.ext fun i => ?_⟩
    change extend e i = w.val i
    by_cases hi : i < n
    · simp [extend, hi, e, f]
    · rw [extend, dite_eq_right hi, w.fixed _ (by omega)]

private theorem card_word (k : ℕ) :
    Nat.card (Word k) = positionalColoredCompositionCount 2 0 k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [positionalColoredCompositionCount_zero, Nat.card_eq_one_iff_exists]
      let w : Word 0 := ⟨id, Function.bijective_id, fun _ _ => rfl,
        ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩⟩
      exact ⟨w, fun v => Word.ext fun i => v.fixed i (Nat.zero_le i)⟩
    | succ n =>
      let e := Equiv.ofBijective (assemble (n := n)) ⟨assemble_injective n, assemble_surjective n⟩
      rw [← Nat.card_congr e, Nat.card_sigma]
      simp only [Nat.card_prod, Nat.card_fin]
      rw [← colorTwoRestrictedCompositions_eq_even]
      rw [ColorTwoRestrictedCompositions.sum_firstPart n
        (fun ps => (ps.map fun p => if 2 ≤ p then p - 1 else p).prod)
        (fun ps => (ps.map fun p => if 2 ≤ p then p - 1 else p).prod)
        (fun p => if 2 ≤ p then p - 1 else p) (fun _ _ => rfl)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [ih (n - r.val) (by omega), colorTwoRestrictedCompositions_eq_even]
      congr 1
      unfold colors
      split_ifs <;> omega

end ColoredSeparable

open ColoredSeparable in
/-- **Even colored compositions and 321-avoiding separable permutations.** For every $k \ge 0$,
the number $e(k) = c_{2,0}(k)$ of even colored compositions of $k$, in which only the parts at
even positions are colored, equals the number of permutations of $\{1, \dots, k\}$ that avoid
the patterns $321$, $2413$ and $3142$, that is, the number of $321$-avoiding separable
permutations of $\{1, \dots, k\}$.

At $k = 0$ both sides equal $1$.

Source: Andrew Li and Hua Wang, *Combinatorics of Positional Colored Compositions*, INTEGERS 26
(2026), Article A49, Theorem 7 (pp. 10–11) (`integers-2026-A49-thm-7`). -/
public theorem even_eq_card_separable_321_avoiding (k : ℕ) :
    positionalColoredCompositionCount 2 0 k =
      Nat.card {σ : Equiv.Perm (Fin k) //
        (¬ ∃ a b c : Fin k, a < b ∧ b < c ∧ σ c < σ b ∧ σ b < σ a) ∧
        (¬ ∃ a b c d : Fin k, a < b ∧ b < c ∧ c < d ∧ σ c < σ a ∧ σ a < σ d ∧ σ d < σ b) ∧
        (¬ ∃ a b c d : Fin k, a < b ∧ b < c ∧ c < d ∧ σ b < σ d ∧ σ d < σ a ∧ σ a < σ c)} :=
  (card_word k).symm.trans (equiv_word k).symm

end MetaMathlibExt
