/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Stirling

/-!
# Transpositions and the number of cycles of a permutation

Multiplying a permutation `σ` on the left by a transposition `swap x y` (`x ≠ y`) joins the cycles
of `x` and `y` into one when they differ, and splits their common cycle into two when they agree;
so the number of cycles `cycleQuotientCount`, counting fixed points, drops or rises by one. The
cycles of `swap x y` are `{x, y}` and singletons, so joining an equivalence relation with
`SameCycle.setoid (swap x y)` merges the classes of `x` and `y`, which is how the partitions are
compared here. As a consequence, a product of `m` transpositions has at least `n - m` cycles on a
type with `n` elements.

## Main statements

* `sameCycle_swap_mul_iff`: after the transposition, `x` and `y` share a cycle exactly when they
  did not before.
* `sameCycle_setoid_swap_mul_of_not_sameCycle`, `sameCycle_setoid_eq_swap_mul_sup`: the cycles
  after a join and before a split, as a merge of two classes.
* `cycleQuotientCount_swap_mul_of_not_sameCycle`, `cycleQuotientCount_swap_mul_of_sameCycle`: the
  number of cycles drops or rises by one.
* `card_sub_cycleQuotientCount_le_length`: a product `σ` of `m` transpositions has
  `card α - cycleQuotientCount σ ≤ m`.

The lower bound is Lemma 1 of C. L. Lu, Y. L. Huang, T. C. Wang and H.-T. Chiu, *Analysis of
circular genome rearrangement by fusions, fissions and block-interchanges*, BMC Bioinformatics 7
(2006), 295, whose proof uses the join and split description of a transposition, due to J. Meidanis
and Z. Dias. The proof of that description here compares the two partitions merged with `{x, y}`
and uses the parity of the number of cycles.
-/

@[expose] public section

namespace MetaMathlibExt

open Equiv Equiv.Perm

variable {α : Type*}

/-! ### Cycles inside the classes of an equivalence relation -/

-- The cycles of `τ` lie in the classes of `s` as soon as every element is related to its image.
theorem sameCycle_setoid_le_iff {τ : Perm α} {s : Setoid α} :
    SameCycle.setoid τ ≤ s ↔ ∀ z, s z (τ z) := by
  refine ⟨fun h z => h (SameCycle.refl τ z |>.trans ⟨1, by simp⟩), fun h => ?_⟩
  have hpow : ∀ (n : ℕ) (z : α), s z ((τ ^ n) z) := by
    intro n
    induction n with
    | zero => exact fun z => s.refl' z
    | succ n ih => exact fun z => s.trans' (ih z) (by rw [pow_succ', Perm.mul_apply]; exact h _)
  have hneg : ∀ (n : ℕ) (z : α), s z ((τ ^ n)⁻¹ z) := fun n z => by
    simpa using s.symm' (hpow n ((τ ^ n)⁻¹ z))
  rw [Setoid.le_def]
  rintro x y ⟨k, rfl⟩
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using hpow n x
  · simpa [zpow_neg] using hneg n x

-- The cycles of the inverse are those of the permutation.
theorem sameCycle_setoid_inv (τ : Perm α) : SameCycle.setoid τ⁻¹ = SameCycle.setoid τ :=
  Setoid.ext fun _ _ => sameCycle_inv

-- A coarser equivalence relation has at most as many classes.
theorem natCard_quotient_le_of_le [Finite α] {s t : Setoid α} (h : s ≤ t) :
    Nat.card (Quotient t) ≤ Nat.card (Quotient s) :=
  Nat.card_le_card_of_surjective (Setoid.map_of_le h)
    (fun c => Quotient.inductionOn c fun a => ⟨Quotient.mk s a, rfl⟩)

/-! ### The cycles of a transposition and the merge of two classes -/

section Merge

variable [DecidableEq α]

-- The cycles of `swap x y`: `x` and `y` share one, and every other element is alone.
theorem sameCycle_swap_iff {x y a b : α} :
    (swap x y).SameCycle a b ↔ a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  constructor
  · intro h
    by_cases ha : a = x ∨ a = y
    · -- `{x, y}` is invariant, so `b` lies in it too.
      have hker : SameCycle.setoid (swap x y) ≤ Setoid.ker fun z => decide (z = x ∨ z = y) := by
        refine sameCycle_setoid_le_iff.2 fun z => ?_
        rw [Setoid.ker_def]
        by_cases hx : z = x
        · subst hx; simp
        by_cases hy : z = y
        · subst hy; simp
        rw [swap_apply_of_ne_of_ne hx hy]
      have hb : decide (a = x ∨ a = y) = decide (b = x ∨ b = y) := hker h
      have hb' : b = x ∨ b = y := by simpa [ha] using hb.symm
      rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp
    · simp only [not_or] at ha
      exact Or.inl (h.eq_of_left (swap_apply_of_ne_of_ne ha.1 ha.2))
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact SameCycle.refl _ _
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp⟩

-- Joining `s` with the cycles of `swap x y` merges the classes of `x` and `y`.
theorem sup_sameCycle_setoid_swap_iff {s : Setoid α} {x y a b : α} :
    (s ⊔ SameCycle.setoid (swap x y)) a b ↔ s a b ∨ (s a x ∧ s y b) ∨ (s a y ∧ s x b) := by
  -- The right side is an equivalence relation containing `s` and the cycles of `swap x y`.
  let m : Setoid α :=
    { r := fun a b => s a b ∨ (s a x ∧ s y b) ∨ (s a y ∧ s x b)
      iseqv :=
        { refl := fun a => Or.inl (s.refl' a)
          symm := by
            rintro a b (h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
            · exact Or.inl (s.symm' h)
            · exact Or.inr (Or.inr ⟨s.symm' h₂, s.symm' h₁⟩)
            · exact Or.inr (Or.inl ⟨s.symm' h₂, s.symm' h₁⟩)
          trans := by
            rintro a b c (h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) (k | ⟨k₁, k₂⟩ | ⟨k₁, k₂⟩)
            · exact Or.inl (s.trans' h k)
            · exact Or.inr (Or.inl ⟨s.trans' h k₁, k₂⟩)
            · exact Or.inr (Or.inr ⟨s.trans' h k₁, k₂⟩)
            · exact Or.inr (Or.inl ⟨h₁, s.trans' h₂ k⟩)
            · exact Or.inr (Or.inl ⟨h₁, k₂⟩)
            · exact Or.inl (s.trans' h₁ k₂)
            · exact Or.inr (Or.inr ⟨h₁, s.trans' h₂ k⟩)
            · exact Or.inl (s.trans' h₁ k₂)
            · exact Or.inr (Or.inr ⟨h₁, k₂⟩) } }
  have hle : s ⊔ SameCycle.setoid (swap x y) ≤ m := by
    refine sup_le (fun a b h => Or.inl h) (fun a b h => ?_)
    rcases sameCycle_swap_iff.1 h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (s.refl' a)
    · exact Or.inr (Or.inl ⟨s.refl' a, s.refl' b⟩)
    · exact Or.inr (Or.inr ⟨s.refl' a, s.refl' b⟩)
  refine ⟨fun h => hle h, ?_⟩
  have hs : s ≤ s ⊔ SameCycle.setoid (swap x y) := le_sup_left
  have hxy : (s ⊔ SameCycle.setoid (swap x y)) x y :=
    (le_sup_right : SameCycle.setoid (swap x y) ≤ _)
      (sameCycle_swap_iff.2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  rintro (h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
  · exact hs h
  · exact Setoid.trans' _ (Setoid.trans' _ (hs h₁) hxy) (hs h₂)
  · exact Setoid.trans' _ (Setoid.trans' _ (hs h₁) (Setoid.symm' _ hxy)) (hs h₂)

-- The merge is the least equivalence relation containing `s` that relates `x` and `y`.
theorem sup_sameCycle_setoid_swap_le_iff {s t : Setoid α} {x y : α} :
    s ⊔ SameCycle.setoid (swap x y) ≤ t ↔ s ≤ t ∧ t x y := by
  refine ⟨fun h => ⟨le_sup_left.trans h, h (sup_sameCycle_setoid_swap_iff.2
    (Or.inr (Or.inl ⟨s.refl' x, s.refl' y⟩)))⟩, fun ⟨hst, hxy⟩ => ?_⟩
  intro a b hab
  rcases sup_sameCycle_setoid_swap_iff.1 hab with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact hst h
  · exact t.trans' (t.trans' (hst h₁) hxy) (hst h₂)
  · exact t.trans' (t.trans' (hst h₁) (t.symm' hxy)) (hst h₂)

-- Merging the classes of two related elements changes nothing.
theorem sup_sameCycle_setoid_swap_eq_self {s : Setoid α} {x y : α} (h : s x y) :
    s ⊔ SameCycle.setoid (swap x y) = s :=
  le_antisymm (sup_sameCycle_setoid_swap_le_iff.2 ⟨le_rfl, h⟩) le_sup_left

-- Merging the classes of two unrelated elements removes exactly one class.
theorem natCard_quotient_sup_sameCycle_setoid_swap [Finite α] {s : Setoid α} {x y : α}
    (h : ¬ s x y) :
    Nat.card (Quotient (s ⊔ SameCycle.setoid (swap x y))) + 1 = Nat.card (Quotient s) := by
  classical
  set t := s ⊔ SameCycle.setoid (swap x y) with ht
  have hst : s ≤ t := le_sup_left
  let g : {c : Quotient s // c ≠ Quotient.mk s y} → Quotient t :=
    fun c => Setoid.map_of_le hst c.1
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨c, hc⟩ ⟨d, hd⟩ hcd
      induction c using Quotient.inductionOn with | h a => ?_
      induction d using Quotient.inductionOn with | h b => ?_
      have hay : ¬ s a y := fun hay => hc (Quotient.sound hay)
      have hby : ¬ s b y := fun hby => hd (Quotient.sound hby)
      have hab : t a b := Quotient.exact hcd
      rcases sup_sameCycle_setoid_swap_iff.1 hab with hab | ⟨-, hyb⟩ | ⟨hay', -⟩
      · exact Subtype.ext (Quotient.sound hab)
      · exact absurd (s.symm' hyb) hby
      · exact absurd hay' hay
    · intro c
      induction c using Quotient.inductionOn with | h a => ?_
      by_cases hay : s a y
      · refine ⟨⟨Quotient.mk s x, fun hx => h (Quotient.exact hx)⟩, ?_⟩
        change Quotient.mk t x = Quotient.mk t a
        exact Quotient.sound
          (sup_sameCycle_setoid_swap_iff.2 (Or.inr (Or.inl ⟨s.refl' x, s.symm' hay⟩)))
      · exact ⟨⟨Quotient.mk s a, fun ha => hay (Quotient.exact ha)⟩, rfl⟩
  rw [← Nat.card_eq_of_bijective g hg, ← Finite.card_option,
    Nat.card_congr (Equiv.optionSubtypeNe (Quotient.mk s y))]

-- Merging two classes removes at most one class.
theorem natCard_quotient_le_sup_sameCycle_setoid_swap_add_one [Finite α] (s : Setoid α)
    (x y : α) :
    Nat.card (Quotient s) ≤ Nat.card (Quotient (s ⊔ SameCycle.setoid (swap x y))) + 1 := by
  by_cases h : s x y
  · rw [sup_sameCycle_setoid_swap_eq_self h]; exact Nat.le_succ _
  · exact (natCard_quotient_sup_sameCycle_setoid_swap h).ge

end Merge

/-! ### Multiplying by a transposition -/

section Transposition

variable [DecidableEq α]

-- After and before `swap x y`, the partitions merged with `{x, y}` agree.
theorem sameCycle_setoid_swap_mul_sup (σ : Perm α) (x y : α) :
    SameCycle.setoid (swap x y * σ) ⊔ SameCycle.setoid (swap x y) =
      SameCycle.setoid σ ⊔ SameCycle.setoid (swap x y) := by
  -- Each element is related to its image under `swap x y * ρ` in `ρ`'s partition merged with
  -- `{x, y}`; and `σ = swap x y * (swap x y * σ)`.
  have key : ∀ ρ : Perm α, SameCycle.setoid (swap x y * ρ) ⊔ SameCycle.setoid (swap x y) ≤
      SameCycle.setoid ρ ⊔ SameCycle.setoid (swap x y) := by
    intro ρ
    refine sup_sameCycle_setoid_swap_le_iff.2 ⟨sameCycle_setoid_le_iff.2 fun z => ?_, ?_⟩
    · refine sup_sameCycle_setoid_swap_iff.2 ?_
      rw [Perm.mul_apply]
      have hz : ρ.SameCycle z (ρ z) := ⟨1, by simp⟩
      by_cases hx : ρ z = x
      · rw [hx, swap_apply_left]
        exact Or.inr (Or.inl ⟨hx ▸ hz, SameCycle.refl _ _⟩)
      by_cases hy : ρ z = y
      · rw [hy, swap_apply_right]
        exact Or.inr (Or.inr ⟨hy ▸ hz, SameCycle.refl _ _⟩)
      rw [swap_apply_of_ne_of_ne hx hy]
      exact Or.inl hz
    · exact sup_sameCycle_setoid_swap_iff.2 (Or.inr (Or.inl ⟨SameCycle.refl _ _,
        SameCycle.refl _ _⟩))
  refine le_antisymm (key σ) ?_
  have := key (swap x y * σ)
  rwa [← mul_assoc, swap_mul_self, one_mul] at this

-- The sign of a permutation is `(-1) ^ (card α + cycleQuotientCount σ)`.
theorem sign_eq_neg_one_pow_card_add_cycleQuotientCount [Fintype α] (σ : Perm α) :
    sign σ = (-1 : ℤˣ) ^ (Fintype.card α + cycleQuotientCount σ) := by
  rw [sign_of_cycleType, cycleQuotientCount_eq, card_fixedPoints]
  have hle : σ.cycleType.sum ≤ Fintype.card α := by
    rw [sum_cycleType]; exact Finset.card_le_univ _
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, Nat.add_sub_cancel_left]
  have hexp : σ.cycleType.sum + k + (Multiset.card σ.cycleType + k) =
      σ.cycleType.sum + Multiset.card σ.cycleType + 2 * k := by ring
  rw [hexp, pow_add _ (σ.cycleType.sum + Multiset.card σ.cycleType) (2 * k), pow_mul, neg_one_sq,
    one_pow, mul_one]

-- `x` and `y` share a cycle after `swap x y` exactly when they did not before; the numbers of
-- cycles then differ by one.
theorem sameCycle_swap_mul_iff_and_cycleQuotientCount [Fintype α] {σ : Perm α} {x y : α}
    (hxy : x ≠ y) :
    ((swap x y * σ).SameCycle x y ↔ ¬ σ.SameCycle x y) ∧
      (σ.SameCycle x y → cycleQuotientCount (swap x y * σ) = cycleQuotientCount σ + 1) ∧
      (¬ σ.SameCycle x y → cycleQuotientCount (swap x y * σ) + 1 = cycleQuotientCount σ) := by
  set τ := swap x y * σ
  -- Both partitions merged with `{x, y}` have the same number of classes.
  have hcount : ∀ ρ : Perm α, Nat.card (Quotient (SameCycle.setoid ρ ⊔
      SameCycle.setoid (swap x y))) + (if ρ.SameCycle x y then 0 else 1) =
        cycleQuotientCount ρ := by
    intro ρ
    split_ifs with h
    · rw [sup_sameCycle_setoid_swap_eq_self (s := SameCycle.setoid ρ) h]; rfl
    · exact natCard_quotient_sup_sameCycle_setoid_swap (s := SameCycle.setoid ρ) h
  have hσ := hcount σ
  have hτ := hcount τ
  rw [sameCycle_setoid_swap_mul_sup σ x y] at hτ
  -- The numbers of cycles have opposite parities.
  have hpar : sign τ = -sign σ := by rw [map_mul, sign_swap hxy, neg_one_mul]
  rw [sign_eq_neg_one_pow_card_add_cycleQuotientCount,
    sign_eq_neg_one_pow_card_add_cycleQuotientCount] at hpar
  have hodd : cycleQuotientCount τ ≠ cycleQuotientCount σ := by
    intro he
    rw [he] at hpar
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (Fintype.card α + cycleQuotientCount σ)) with h | h <;>
      rw [h] at hpar <;> exact absurd hpar (by decide)
  have hst : τ.SameCycle x y ↔ ¬ σ.SameCycle x y := by
    by_cases hs : σ.SameCycle x y <;> by_cases ht : τ.SameCycle x y
    · exfalso; simp only [hs, ht, ite_true] at hσ hτ; omega
    · simp [hs, ht]
    · simp [hs, ht]
    · exfalso; simp only [hs, ht, ite_false] at hσ hτ; omega
  refine ⟨hst, fun hs => ?_, fun hs => ?_⟩
  · have ht : ¬ τ.SameCycle x y := fun ht => hst.1 ht hs
    simp only [hs, ht, ite_true, ite_false] at hσ hτ; omega
  · have ht : τ.SameCycle x y := hst.2 hs
    simp only [hs, ht, ite_true, ite_false] at hσ hτ; omega

theorem sameCycle_swap_mul_iff [Finite α] {σ : Perm α} {x y : α} (hxy : x ≠ y) :
    (swap x y * σ).SameCycle x y ↔ ¬ σ.SameCycle x y :=
  have := Fintype.ofFinite α
  (sameCycle_swap_mul_iff_and_cycleQuotientCount hxy).1

theorem cycleQuotientCount_swap_mul_of_sameCycle [Fintype α] {σ : Perm α} {x y : α}
    (hxy : x ≠ y) (h : σ.SameCycle x y) :
    cycleQuotientCount (swap x y * σ) = cycleQuotientCount σ + 1 :=
  (sameCycle_swap_mul_iff_and_cycleQuotientCount hxy).2.1 h

theorem cycleQuotientCount_swap_mul_of_not_sameCycle [Fintype α] {σ : Perm α} {x y : α}
    (h : ¬ σ.SameCycle x y) :
    cycleQuotientCount (swap x y * σ) + 1 = cycleQuotientCount σ :=
  (sameCycle_swap_mul_iff_and_cycleQuotientCount
    (by rintro rfl; exact h (SameCycle.refl σ x))).2.2 h

-- A join: the cycles of `swap x y * σ` are those of `σ` with the cycles of `x` and `y` merged.
theorem sameCycle_setoid_swap_mul_of_not_sameCycle [Finite α] {σ : Perm α} {x y : α}
    (h : ¬ σ.SameCycle x y) :
    SameCycle.setoid (swap x y * σ) = SameCycle.setoid σ ⊔ SameCycle.setoid (swap x y) := by
  have hxy : x ≠ y := by rintro rfl; exact h (SameCycle.refl σ x)
  rw [← sameCycle_setoid_swap_mul_sup, sup_sameCycle_setoid_swap_eq_self
    ((sameCycle_swap_mul_iff hxy).2 h)]

-- A split: the cycle of `σ` through `x` and `y` is the union of two cycles of `swap x y * σ`.
theorem sameCycle_setoid_eq_swap_mul_sup {σ : Perm α} {x y : α} (h : σ.SameCycle x y) :
    SameCycle.setoid σ = SameCycle.setoid (swap x y * σ) ⊔ SameCycle.setoid (swap x y) := by
  rw [sameCycle_setoid_swap_mul_sup, sup_sameCycle_setoid_swap_eq_self h]

-- Multiplying on the right by `swap x y` acts on whether `x` and `y` share a cycle as multiplying
-- on the left does.
theorem sameCycle_mul_swap_iff [Finite α] {σ : Perm α} {x y : α} (hxy : x ≠ y) :
    (σ * swap x y).SameCycle x y ↔ ¬ σ.SameCycle x y := by
  rw [← sameCycle_inv, mul_inv_rev, swap_inv, sameCycle_swap_mul_iff hxy, sameCycle_inv]

end Transposition

/-! ### The number of cycles -/

section Count

variable [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
theorem cycleQuotientCount_one : cycleQuotientCount (1 : Perm α) = Fintype.card α := by
  classical
  rw [cycleQuotientCount_eq, cycleType_one, Multiset.card_zero, zero_add]
  exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl)

omit [DecidableEq α] in
theorem cycleQuotientCount_inv (σ : Perm α) : cycleQuotientCount σ⁻¹ = cycleQuotientCount σ := by
  unfold cycleQuotientCount
  rw [sameCycle_setoid_inv]

omit [DecidableEq α] in
theorem cycleQuotientCount_le_card (σ : Perm α) : cycleQuotientCount σ ≤ Fintype.card α := by
  classical
  rw [← cycleQuotientCount_one]
  exact natCard_quotient_le_of_le (s := SameCycle.setoid 1) fun a b h => by
    rw [show a = b from sameCycle_one.1 h]

theorem cycleQuotientCount_mul_swap_of_sameCycle {σ : Perm α} {x y : α} (hxy : x ≠ y)
    (h : σ.SameCycle x y) :
    cycleQuotientCount (σ * swap x y) = cycleQuotientCount σ + 1 := by
  rw [← cycleQuotientCount_inv, mul_inv_rev, swap_inv,
    cycleQuotientCount_swap_mul_of_sameCycle hxy (sameCycle_inv.2 h), cycleQuotientCount_inv]

-- Each transposition changes the number of cycles by one.
theorem cycleQuotientCount_le_swap_mul_add_one {τ : Perm α} (hτ : τ.IsSwap) (σ : Perm α) :
    cycleQuotientCount σ ≤ cycleQuotientCount (τ * σ) + 1 := by
  obtain ⟨x, y, hxy, rfl⟩ := hτ
  by_cases h : σ.SameCycle x y
  · rw [cycleQuotientCount_swap_mul_of_sameCycle hxy h]; omega
  · rw [← cycleQuotientCount_swap_mul_of_not_sameCycle h]

-- A product `σ` of `m` transpositions has `card α - cycleQuotientCount σ ≤ m`
-- (Lu, Huang, Wang and Chiu, Lemma 1).
theorem card_sub_cycleQuotientCount_le_length {l : List (Perm α)} (hl : ∀ τ ∈ l, τ.IsSwap) :
    Fintype.card α - cycleQuotientCount l.prod ≤ l.length := by
  induction l with
  | nil => simp [cycleQuotientCount_one]
  | cons τ l ih =>
    rw [List.prod_cons, List.length_cons]
    have h₁ := ih fun τ' hτ' => hl τ' (List.mem_cons_of_mem _ hτ')
    have h₂ := cycleQuotientCount_le_swap_mul_add_one (hl τ List.mem_cons_self) l.prod
    omega

end Count

end MetaMathlibExt
