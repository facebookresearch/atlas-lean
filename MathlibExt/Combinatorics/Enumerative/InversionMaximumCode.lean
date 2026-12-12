/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSets
import all MathlibExt.Combinatorics.Enumerative.InversionSequenceWilf201210
import all MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilf010102120FiveClasses
import Mathlib.Data.List.Triplewise

/-! # Encoding six-pattern avoiders at their maximum

Keep the position and value of the positive maximum and the sorted list of the remaining
entries. This information determines a unique avoider of each of the three classes. The map
preserves the positive values, not necessarily the left-to-right maxima. In the first two classes,
take the smallest entries for the prefix and put the others after the maximum in decreasing or
increasing order. In the third, take the largest entries for the prefix and put the spare
zeros after the maximum. The all-zero word needs no maximum code.
-/

namespace MetaMathlibExt.InversionMaxCode

open invSeq_wilf_000_010_100_120_101_110 (IsInversion)

private inductive Mode where | down | up | zeros

private def patterns : Mode → Set (Fin 3 → ℕ)
  | .down => {![0, 1, 1], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0], ![2, 0, 1]}
  | .up => {![0, 1, 1], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0], ![2, 1, 0]}
  | .zeros => {![0, 1, 1], ![0, 2, 1], ![1, 0, 2], ![1, 1, 0], ![2, 0, 1], ![2, 1, 0]}

-- The sorted remainder is nondecreasing, with equality allowed only at zero.
private abbrev R (x y : ℕ) := x < y ∨ x = 0 ∧ y = 0
private abbrev uniq (x y : ℕ) := x = y → x = 0
private def rule (m : Mode) (x y z : ℕ) : Prop := ∀ p ∈ patterns m, ¬ InvSeqPatternSameOrder x y z p

-- On inversion words the first zero witnesses every repetition of a positive value.
private lemma relation (m : Mode) (a b c : ℕ) : rule m a b c ↔
    (a < b → b ≠ c) ∧ (a = b → a ≤ c) ∧ (b < a → c ≤ a) ∧
    match m with
    | .down => (b < a → c ≠ a) ∧ (a < b → a ≤ c) ∧ (b < a → c < a → c ≤ b)
    | .up => (b < a → c ≠ a) ∧ (a < b → a ≤ c) ∧ (b < a → c < a → b ≤ c)
    | .zeros => (a < c → c < b → False) ∧ (b < a → c < a → c = b) := by
  cases m <;> simp [rule, patterns, invSeqPatternSameOrder_iff] <;> omega

private lemma nodup_pos {m l} (hi : IsInversion l) (ht : l.Triplewise (rule m)) :
    l.Pairwise uniq := by
  cases l with
  | nil => simp
  | cons x xs =>
    have hz : x = 0 := Nat.le_zero.mp (hi 0 (by simp))
    subst x
    rw [List.pairwise_cons]; refine ⟨by simp [uniq], ?_⟩
    exact (List.triplewise_cons.mp ht).1.imp fun {a b} h he ↦ by
      have hh := ((relation ..).mp h).1
      by_contra h0; exact hh (Nat.pos_of_ne_zero h0) he

private def tailOrder (m : Mode) (a b : ℕ) : Prop := match m with
  | .down => R b a
  | .up => R a b
  | .zeros => a = 0 ∧ b = 0

private structure Shape (m : Mode) (p t : List ℕ) : Prop where
  left : p.Pairwise R
  right : t.Pairwise (tailOrder m)
  cross : ∀ x ∈ p, ∀ y ∈ t, match m with
    | .zeros => y = 0
    | _ => R x y
  zeroTail : m = .zeros → ∀ y ∈ t, y = 0

private lemma shaped {m p a t} (hp : ∀ x ∈ p, x < a) (ht : ∀ y ∈ t, y < a)
    (ha : 0 < a) (hi : IsInversion (p ++ a :: t)) (good : (p ++ a :: t).Triplewise (rule m)) :
    Shape m p t := by
  obtain ⟨_, htail, hcross, hpre⟩ := List.triplewise_append.mp good
  obtain ⟨hup, hut, huc⟩ := List.pairwise_append.mp (nodup_pos hi good)
  have left : p.Pairwise R := ((hpre a (by simp)).and hup).imp_of_mem fun {x y} hx hy ⟨h, u⟩ ↦ by
    have := hp x hx; have := hp y hy; have := ((relation ..).mp h).2.2.1
    unfold R uniq at *; omega
  have zeroTail (e : m = .zeros) (y) (hy : y ∈ t) : y = 0 := by
    subst m
    obtain ⟨x, hx, hz⟩ : ∃ x ∈ p, x = 0 := by
      cases p with
      | nil => have h := hi 0 (by simp); simp at h; omega
      | cons x p => have h := hi 0 (by simp); exact ⟨x, by simp, by simpa using h⟩
    subst x
    have h := (List.pairwise_cons.mp (hcross 0 hx)).1 y hy
    have bad : 0 < y → y < a → False := ((relation ..).mp h).2.2.2.1
    exact Nat.eq_zero_of_not_pos (fun hpos ↦ bad hpos (ht y hy))
  refine ⟨left, ?_, ?_, zeroTail⟩
  · apply ((List.triplewise_cons.mp htail).1.and (List.pairwise_cons.mp hut).2).imp_of_mem
    intro x y hx hy h
    obtain ⟨h, u⟩ := h; have hh := (relation ..).mp h; have := ht x hx; have := ht y hy
    cases m <;> simp only [tailOrder, R, uniq] at *
    · obtain ⟨_, _, _, _, _, h⟩ := hh; grind
    · obtain ⟨_, _, _, _, _, h⟩ := hh; grind
    · exact ⟨zeroTail (by trivial) _ hx, zeroTail (by trivial) _ hy⟩
  · intro x hx y hy
    have h := (relation ..).mp ((List.pairwise_cons.mp (hcross x hx)).1 y hy)
    have u := huc x hx y (List.mem_cons_of_mem _ hy)
    have := hp x hx; have := ht y hy
    cases m <;> simp only [R, uniq] at *
    · grind
    · grind
    · exact zeroTail (by trivial) _ hy

private lemma triples {l : List ℕ} {r : ℕ → ℕ → Prop} {f : ℕ → ℕ → ℕ → Prop}
    (h : l.Pairwise r) (imp : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, r x y → r x z → r y z → f x y z) :
    l.Triplewise f := by
  rw [List.triplewise_iff_getElem]; intro i j k hij hjk hk
  have hi : i < l.length := by omega
  have hj : j < l.length := by omega
  have pair := List.pairwise_iff_getElem.mp h
  exact imp _ (List.getElem_mem hi) _ (List.getElem_mem hj) _ (List.getElem_mem hk)
    (pair i j hi hj hij) (pair i k hi hk (hij.trans hjk)) (pair j k hj hk hjk)

private lemma of_shape {m p a t} (hp : ∀ x ∈ p, x < a) (ht : ∀ y ∈ t, y < a)
    (sh : Shape m p t) : (p ++ a :: t).Triplewise (rule m) := by
  obtain ⟨left, right, cross, zeroTail⟩ := sh
  apply List.triplewise_append.mpr; refine ⟨?_, List.triplewise_cons.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · apply triples left; intro x _ y _ z _ h₁ h₂ h₃
    apply (relation ..).mpr; cases m <;> simp only [R] at * <;> omega
  · apply right.imp_of_mem; intro x y hx hy h
    have := ht x hx; have := ht y hy
    apply (relation ..).mpr; cases m <;> simp only [tailOrder, R] at * <;> omega
  · apply triples right; intro x _ y _ z _ h₁ h₂ h₃
    apply (relation ..).mpr; cases m <;> simp only [tailOrder, R] at * <;> omega
  · intro x hx; apply List.pairwise_cons.mpr; constructor
    · intro y hy; have hh := cross x hx y hy; have := hp x hx; have := ht y hy
      apply (relation ..).mpr; cases m <;> simp only [R] at * <;> omega
    · apply right.imp_of_mem; intro y z hy hz h
      have c₁ := cross x hx y hy; have c₂ := cross x hx z hz
      apply (relation ..).mpr; cases m <;> simp only [tailOrder, R] at * <;> omega
  · intro z hz; apply left.imp_of_mem; intro x y hx hy h
    apply (relation ..).mpr
    rcases List.mem_cons.mp hz with rfl | hz
    · have := hp x hx; have := hp y hy; cases m <;> simp only [R] at * <;> omega
    · have c₁ := cross x hx z hz; have c₂ := cross y hy z hz
      cases m <;> simp only [R] at * <;> omega

-- A positive letter in a sorted list is followed only by strictly larger letters.
private lemma room {l : List ℕ} (s : l.Pairwise R) {a : ℕ} (h : ∀ x ∈ l, x < a)
    (i : ℕ) (hi : i < l.length) (pos : 0 < l[i]) : l[i] + (l.length - i - 1) < a := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    obtain ⟨left, tail⟩ := List.pairwise_cons.mp s
    have ht := fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    cases i with
    | succ i => simpa using ih tail ht i (by simpa using hi) pos
    | zero =>
      cases l with
      | nil => simpa using h x (by simp)
      | cons y ys =>
        have lt : x < y := (left y (by simp)).resolve_right (fun h ↦ (Nat.ne_of_gt pos) h.1)
        have he := ih tail ht 0 (by simp) (show 0 < y by omega)
        simp only [List.getElem_cons_zero, List.length_cons, Nat.sub_zero, Nat.add_one_sub_one] at *
        omega

private lemma inversion {p t : List ℕ} {a : ℕ} (s : p.Pairwise R) (hp : ∀ x ∈ p, x < a)
    (ht : ∀ y ∈ t, y < a) (bound : a ≤ p.length) : IsInversion (p ++ a :: t) := by
  apply FiveClasses.bound_join _ _ _ _ bound (fun y hy ↦ (ht y hy).le)
  intro i hi; by_cases hz : p[i] = 0
  · simp [hz]
  · have := room s hp i hi (Nat.pos_of_ne_zero hz); omega

private def orient (m : Mode) (t : List ℕ) := match m with
  | .down => t.reverse
  | _ => t

-- The sorted remainder is split at the position of the maximum, except in the
-- zero-tail class: there we move the initial spare zeros to the end of the word.
private def pre (m : Mode) (j : ℕ) (l : List ℕ) := match m with
  | .zeros => l.drop (l.length - j)
  | _ => l.take j
private def post (m : Mode) (j : ℕ) (l : List ℕ) := match m with
  | .zeros => l.take (l.length - j)
  | _ => orient m (l.drop j)
private def norm (m : Mode) (p t : List ℕ) := match m with
  | .zeros => t ++ p
  | _ => p ++ orient m t

private structure Key (n : ℕ) where
  j : ℕ
  a : ℕ
  l : List ℕ
  len : l.length + 1 = n
  cut : j ≤ l.length
  bound : a ≤ j
  pos : 0 < a
  sorted : l.Pairwise R
  small : ∀ x ∈ l, x < a

private lemma pre_len {n} (k : Key n) (m : Mode) : (pre m k.j k.l).length = k.j := by
  have := k.cut; cases m <;> simp [pre] <;> omega

private lemma normalize {n} (k : Key n) (m : Mode) :
    norm m (pre m k.j k.l) (post m k.j k.l) = k.l := by
  cases m <;> simp [pre, post, orient, norm]

private lemma render_shape {n} (k : Key n) (m : Mode) :
    Shape m (pre m k.j k.l) (post m k.j k.l) := by
  have cut (i : ℕ) := List.pairwise_append.mp ((List.take_append_drop i k.l).symm ▸ k.sorted)
  have zeros (x : ℕ) (hx : x ∈ k.l.take (k.l.length - k.j)) : x = 0 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hj := k.cut; have hb := k.bound; simp only [List.length_take, Nat.lt_min] at hi
    rw [List.getElem_take]; by_contra h
    have := room k.sorted k.small i hi.2 (Nat.pos_of_ne_zero h); omega
  cases m with
  | down =>
    obtain ⟨hp, ht, hc⟩ := cut k.j
    exact ⟨hp, List.pairwise_reverse.mpr ht, fun x hx y hy ↦ hc x hx y (List.mem_reverse.mp hy),
      fun h ↦ by contradiction⟩
  | up =>
    obtain ⟨hp, ht, hc⟩ := cut k.j
    exact ⟨hp, ht, hc, fun h ↦ by contradiction⟩
  | zeros =>
    refine ⟨k.sorted.drop, ?_, fun _ _ ↦ zeros, fun _ ↦ zeros⟩
    apply List.pairwise_iff_getElem.mpr; intro i j hi hj _
    exact ⟨zeros _ (List.getElem_mem hi), zeros _ (List.getElem_mem hj)⟩

private lemma norm_mem (m : Mode) (p t : List ℕ) (x : ℕ) :
    x ∈ norm m p t ↔ x ∈ p ∨ x ∈ t := by cases m <;> simp [norm, orient, or_comm]

private lemma norm_len (m : Mode) (p t : List ℕ) : (norm m p t).length = p.length + t.length := by
  cases m <;> simp [norm, orient, Nat.add_comm]

private lemma norm_sorted {m p t} (s : Shape m p t) : (norm m p t).Pairwise R := by
  obtain ⟨hp, ht, hc, hz⟩ := s
  cases m with
  | up => exact List.pairwise_append.mpr ⟨hp, ht, hc⟩
  | down => exact List.pairwise_append.mpr ⟨hp, List.pairwise_reverse.mpr ht,
      fun x hx y hy ↦ hc x hx y (List.mem_reverse.mp hy)⟩
  | zeros =>
    apply List.pairwise_append.mpr; refine ⟨ht.imp (fun h ↦ Or.inr h), hp, ?_⟩
    intro x hx y _; rw [hz rfl x hx]; unfold R; omega

private lemma recover (m : Mode) (p t : List ℕ) :
    pre m p.length (norm m p t) = p ∧ post m p.length (norm m p t) = t := by
  cases m <;> simp [pre, post, orient, norm]

private def body {n} (m : Mode) (k : Key n) := pre m k.j k.l ++ k.a :: post m k.j k.l

private lemma parts_small {n} (m : Mode) (k : Key n) :
    (∀ x ∈ pre m k.j k.l, x < k.a) ∧ (∀ x ∈ post m k.j k.l, x < k.a) := by
  have small (x) (h : x ∈ pre m k.j k.l ∨ x ∈ post m k.j k.l) := k.small x
    (normalize k m ▸ (norm_mem ..).mpr h)
  exact ⟨fun x hx ↦ small x (Or.inl hx), fun x hx ↦ small x (Or.inr hx)⟩

private lemma body_bound {n m} (k : Key n) {x} (h : x ∈ body m k) : x ≤ k.a := by
  rcases List.mem_append.mp h with hp | ht
  · exact ((parts_small m k).1 _ hp).le
  · rcases List.mem_cons.mp ht with rfl | h
    · rfl
    · exact ((parts_small m k).2 _ h).le

private lemma body_contains {n} (m) (k : Key n) : k.a ∈ body m k := by simp [body]

private lemma body_inj {n} (m) : Function.Injective (body (n := n) m) := by
  intro k l eq
  have ea : k.a = l.a := Nat.le_antisymm (body_bound l (eq ▸ body_contains m k))
    (body_bound k (eq.symm ▸ body_contains m l))
  have idx (c : Key n) : (body m c).idxOf c.a = c.j := by
    have h : c.a ∉ pre m c.j c.l := fun h ↦ lt_irrefl _ ((parts_small m c).1 _ h)
    simp [body, List.idxOf_append, h, pre_len]
  have ej : k.j = l.j := by rw [← idx k, eq, ea, idx l]
  obtain ⟨ep, et⟩ := List.append_inj eq ((pre_len k m).trans (ej.trans (pre_len l m).symm))
  have el : k.l = l.l := by
    rw [← normalize k m, ep, (List.cons.inj et).2, normalize]
  cases k; cases l; congr

private abbrev Words (m : Mode) (n : ℕ) := {l : List ℕ // l.length = n ∧ IsInversion l ∧
  l.Triplewise (rule m)}

private def render (m : Mode) (n : ℕ) : Option (Key n) → Words m n
  | none => ⟨List.replicate n 0, List.length_replicate, by simp [IsInversion], by
      apply triples (List.pairwise_replicate.mpr (Or.inr (rfl : (0 : ℕ) = 0)))
      intro x hx y hy z hz _ _ _; have := List.eq_of_mem_replicate hx
      have := List.eq_of_mem_replicate hy; have := List.eq_of_mem_replicate hz
      apply (relation ..).mpr; cases m <;> omega⟩
  | some k => ⟨body m k, by
      have := congrArg List.length (normalize k m); rw [norm_len] at this
      simp only [body, List.length_append, List.length_cons]; have := k.len; omega,
    inversion (render_shape k m).left (parts_small m k).1 (parts_small m k).2
      ((pre_len k m).symm ▸ k.bound),
    of_shape (parts_small m k).1 (parts_small m k).2 (render_shape k m)⟩

private lemma onto (m n) : Function.Surjective (render m n) := by
  rintro ⟨w, hn, hw, good⟩
  by_cases pos : ∃ x ∈ w, 0 < x
  · obtain ⟨x, hx, hpos⟩ := pos
    have hlen : 0 < w.length := List.length_pos_iff.mpr (List.ne_nil_of_mem hx)
    let a := w.maximum_of_length_pos hlen
    have bound : ∀ y ∈ w, y ≤ a := fun y hy ↦ List.le_maximum_of_mem hy
      (List.coe_maximum_of_length_pos hlen).symm
    have ha := hpos.trans_le (bound x hx)
    obtain ⟨p, t, eq, hp, _⟩ :=
      FiveClasses.first_max a w (List.maximum_of_length_pos_mem hlen) bound
    have htu := (List.pairwise_cons.mp (List.pairwise_append.mp (eq ▸ nodup_pos hw good)).2.1).1
    have ht : ∀ y ∈ t, y < a := fun y hy ↦ lt_of_le_of_ne
      (bound _ (eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hy)))
      (fun e ↦ ha.ne' (htu y hy e.symm))
    have inv : IsInversion (p ++ a :: t) := eq ▸ hw
    have ba := (FiveClasses.bound_parts p a t inv).2
    have sh := shaped hp ht ha inv (eq ▸ good)
    let k : Key n := ⟨p.length, a, norm m p t, by rw [norm_len]; simp_all [List.length_cons]; omega,
      by rw [norm_len]; omega, ba, ha, norm_sorted sh,
      fun y hy ↦ ((norm_mem ..).mp hy).elim (hp y) (ht y)⟩
    refine ⟨some k, Subtype.ext ?_⟩
    change pre m p.length (norm m p t) ++ a :: post m p.length (norm m p t) = w
    rw [(recover m p t).1, (recover m p t).2, ← eq]
  · refine ⟨none, Subtype.ext ?_⟩
    apply Eq.symm; apply List.eq_replicate_iff.mpr
    exact ⟨hn, fun x hx ↦ Nat.eq_zero_of_not_pos (fun h ↦ pos ⟨x, hx, h⟩)⟩

private noncomputable def codeEquiv (m : Mode) (n : ℕ) : Option (Key n) ≃ Words m n :=
  Equiv.ofBijective (render m n) ⟨by
    intro u v h
    have ne (k : Key n) : body m k ≠ List.replicate n 0 := fun eq ↦
      k.pos.ne' (List.eq_of_mem_replicate (eq ▸ body_contains m k))
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some v => exact (ne v (congrArg Subtype.val h).symm).elim
    | some u =>
      cases v with
      | none => exact (ne u (congrArg Subtype.val h)).elim
      | some v =>
        have eq : body m u = body m v := congrArg Subtype.val h
        exact congrArg some (body_inj m eq),
    onto m n⟩

private lemma count (m : Mode) (n : ℕ) :
    invSeqAvoidCount (patterns m) n = Nat.card (Option (Key n)) := by
  let e := invSeq_wilf_010_100_101_120_201_210.listEquiv (S := patterns m) (R := rule m)
    (fun _ _ _ ↦ Iff.rfl) n
  have reord : invSeq_wilf_010_100_101_120_201_210.Words (rule m) n ≃ Words m n :=
    Equiv.subtypeEquivRight fun l ↦ by
      simp only [invSeq_wilf_010_100_101_120_201_210.Bounded, IsInversion, Nat.zero_add]
      tauto
  exact Nat.card_congr ((e.trans reord).trans (codeEquiv m n).symm)

end MetaMathlibExt.InversionMaxCode

namespace MetaMathlibExt

open InversionMaxCode in
/-- **Three I-Wilf-equivalent six-pattern sets containing 102 and 110.** Write a length-3 pattern
as the word of its values, so $101$ is the pattern $(1, 0, 1)$, and for a set $B$ of patterns let
$|I_n(B)|$ be the number of inversion sequences of length $n$ that avoid every pattern in $B$.
Let $A_\tau = \{011, 101, 102, 110, 120, \tau\}$ and $C = \{011, 021, 102, 110, 201, 210\}$.
Then $|I_n(A_{201})| = |I_n(A_{210})| = |I_n(C)|$ for every $n \ge 0$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Theorem 14 (`integers-2024-A76-thm-14`). -/
public theorem invSeq_wilf_102_110_six_class :
    invSeqAvoidCount ({![0, 1, 1], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0], ![2, 0, 1]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 1, 1], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0], ![2, 1, 0]}
          : Set (Fin 3 → ℕ)) ∧
    invSeqAvoidCount ({![0, 1, 1], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0], ![2, 1, 0]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 1, 1], ![0, 2, 1], ![1, 0, 2], ![1, 1, 0], ![2, 0, 1], ![2, 1, 0]}
          : Set (Fin 3 → ℕ)) := by
  have same (m m' : Mode) : invSeqAvoidCount (patterns m) = invSeqAvoidCount (patterns m') :=
    funext fun n ↦ (count m n).trans (count m' n).symm
  exact ⟨same .down .up, same .up .zeros⟩

end MetaMathlibExt
