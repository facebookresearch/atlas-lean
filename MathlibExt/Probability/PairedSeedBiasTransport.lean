/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Optimal pairing for partial seed disclosure

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Definition 6.16, p. 178; §6.1.1, Lemma 6.3(7), p. 169. Vadhan defines strong extraction
with the full seed visible. The partial-disclosure matching problem and exact grid-bias error are
derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairedSeedBiasTransport
open Finset Equiv
variable {n : ℕ}

/-- **Residual numerator of one hidden-bit pair.** On a common integer grid of height $H$,
let the first seed have bit-one probability $a/H$ and its partner have bit-one probability
$1-b/H$. Hiding the seed choice makes their deviation from a fair bit $|a-b|/(2H)$. The
integer cost counts the grid thresholds crossed in either direction.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Definition 6.16, p. 178; §6.1.1, Lemma 6.3(7), p. 169. The source defines strong
extraction with the whole seed visible. This pairing cost describes a partially disclosed seed.
-/
def cost (a b : ℕ) := (a-b)+(b-a)

/-- **Conditional bias of the paired law.** For a positive integer grid height and numerators
in the grid (the two upper bounds give the probability interpretation), the deviation of the equal
mixture from probability one half equals the integer
transport cost divided by twice the grid height. Averaging this deviation over uniform pair
labels gives their joint statistical distance from the same labels with a fresh fair bit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Definition 6.16, p. 178; §6.1.1, Lemma 6.3(7), p. 169. Definition 6.16 uses full seed
disclosure. The binary calculation after hiding one of two seeds is derived here. -/
theorem bias (a b H : ℕ) (hH : 0 < H) (_ha : a ≤ H) (_hb : b ≤ H) :
    |((a:ℝ)/H + (1-(b:ℝ)/H))/2-1/2| = cost a b / (2*H:ℝ) := by
  have pos : (0:ℝ) < H := by exact_mod_cast hH
  have e : ((a:ℝ)/H+(1-(b:ℝ)/H))/2-1/2 = ((a:ℝ)-b)/(2*H) := by field_simp; ring
  rw [e,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)*H)]; congr 1
  rcases le_total a b with le|le
  · have h : (a:ℝ) ≤ b := by exact_mod_cast le
    rw [abs_of_nonpos (sub_nonpos.mpr h),cost,Nat.sub_eq_zero_of_le le,zero_add,Nat.cast_sub le]
    ring
  · have h : (b:ℝ) ≤ a := by exact_mod_cast le
    rw [abs_of_nonneg (sub_nonneg.mpr h),cost,Nat.sub_eq_zero_of_le le,add_zero,Nat.cast_sub le]

private lemma indicators (a b H : ℕ) (ha : a ≤ H) (hb : b ≤ H) :
    cost a b = ∑ t ∈ range H, if (t<a) = (t<b) then 0 else 1 := by
  classical
  let A := range a; let B := range b
  have eq : (range H).filter (fun t ↦ ¬((t<a) = (t<b))) = (A \ B) ∪ (B \ A) := by
    ext t; simp [A,B]; omega
  rw [sum_ite]; simp only [sum_const_zero,zero_add,sum_const,smul_eq_mul,mul_one,eq]
  have dis : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr fun _ h k ↦ (mem_sdiff.mp h).2 (mem_sdiff.mp k).1
  rw [card_union_of_disjoint dis,card_sdiff,card_sdiff]; dsimp [A,B]; simp [cost]; omega

/-- **Sorted pairing is optimal.** For two equally long finite lists of seed numerators on a
bounded integer grid, sorted in increasing order in each class, pair equal ranks. This
minimizes total residual cost over all permutations of the second list. The optimum is the
sum, over thresholds, of the absolute differences of their counts above threshold. This
holds with ties and zero multiplicities; it does not require seed outputs to be independent.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Definition 6.16, p. 178; §6.1.1, Lemma 6.3(7), p. 169. Vadhan compares a strong extractor
output with uniform given the full seed. The exact optimal matching for finite-grid partial
disclosure is local. -/
theorem optimal (a b : Fin n → ℕ) (H : ℕ) (ha : ∀ i, a i ≤ H) (hb : ∀ i, b i ≤ H)
    (oa : Monotone a) (ob : Monotone b) (σ : Perm (Fin n)) :
    let A := fun t ↦ univ.filter (fun i ↦ t < a i)
    let B := fun t ↦ univ.filter (fun i ↦ t < b i)
    (∑ i, cost (a i) (b i)) = (∑ t ∈ range H, cost (A t).card (B t).card) ∧
      (∑ i, cost (a i) (b i)) ≤ ∑ i, cost (a i) (b (σ i)) := by
  classical
  intro A B
  have count (t : ℕ) (π : Perm (Fin n)) :
      (∑ i, if (t<a i) = (t<b (π i)) then (0:ℕ) else 1) =
        (A t \ (B t).preimage π π.injective.injOn).card +
          ((B t).preimage π π.injective.injOn \ A t).card := by
    let C := (B t).preimage π π.injective.injOn
    have eq : univ.filter (fun i ↦ ¬((t<a i) = (t<b (π i)))) = (A t \ C) ∪ (C \ A t) := by
      ext i; simp [A,B,C]; omega
    rw [sum_ite]; simp only [sum_const_zero,zero_add,sum_const,smul_eq_mul,mul_one,eq]
    exact card_union_of_disjoint (disjoint_left.mpr fun _ h k ↦
      (mem_sdiff.mp h).2 (mem_sdiff.mp k).1)
  have nested (t : ℕ) : A t ⊆ B t ∨ B t ⊆ A t := by
    by_contra! bad; obtain ⟨i,hi,ni⟩ := not_subset.mp bad.1; obtain ⟨j,hj,nj⟩ := not_subset.mp bad.2
    simp [A,B] at hi ni hj nj; rcases le_total i j with le|le <;> grind [oa le,ob le]
  have bound (t : ℕ) (π : Perm (Fin n)) : cost (A t).card (B t).card ≤
      ∑ i, if (t<a i) = (t<b (π i)) then 0 else 1 := by
    rw [count,card_sdiff,card_sdiff]; let C := (B t).preimage π π.injective.injOn
    have ec : C.card = (B t).card := card_equiv π (fun i ↦ by simp [C])
    have a1 := card_le_card (inter_subset_left (s₁ := C) (s₂ := A t))
    have a2 := card_le_card (inter_subset_right (s₁ := C) (s₂ := A t)); unfold cost
    change _ ≤ (A t).card - (C ∩ A t).card + (C.card - (A t ∩ C).card)
    rw [inter_comm (A t) C]; omega
  have best t : (∑ i, if (t<a i) = (t<b i) then (0:ℕ) else 1) = cost (A t).card (B t).card := by
    have c := count t (Equiv.refl _); simp only [Equiv.refl_apply] at c
    have id : (B t).preimage (Equiv.refl _) (Equiv.refl _).injective.injOn = B t := by ext; simp
    rw [id,card_sdiff,card_sdiff] at c
    refine c.trans ?_; unfold cost; rcases nested t with sub|sub
    · rw [inter_eq_right.mpr sub,inter_eq_left.mpr sub]; have le := card_le_card sub; omega
    · rw [inter_eq_left.mpr sub,inter_eq_right.mpr sub]; have le := card_le_card sub; omega
  have exp (π : Perm (Fin n)) : (∑ i, cost (a i) (b (π i))) =
      ∑ t ∈ range H, ∑ i, if (t<a i) = (t<b (π i)) then 0 else 1 := by
    rw [sum_congr rfl (fun i _ ↦ indicators (a i) (b (π i)) H (ha i) (hb _)),sum_comm]
  have base := (exp (Equiv.refl _)).trans (sum_congr rfl fun t _ ↦ best t)
  exact ⟨base,base.trans_le ((sum_le_sum fun t _ ↦ bound t σ).trans_eq (exp σ).symm)⟩

end MathlibExt.Probability.PairedSeedBiasTransport
