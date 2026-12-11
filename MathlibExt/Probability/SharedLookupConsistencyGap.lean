/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Consistency signal of shared table evaluations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.2, Construction 7.23, pp. 233–234; §6.1.1, Definition 6.2, p. 169. Vadhan repeatedly
evaluates a fixed function on seed restrictions. This information-theoretic calculation averages
over the function and conditions on the addresses; it does not analyze computational hardness of a
fixed function.
-/

@[expose] public section
namespace MathlibExt.Probability.SharedLookupConsistencyGap
open Finset
variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]

/-- **Possible answers to a shared Boolean table.** The supplied address map lists
the public queries. Each table gives a word by looking up its bits at those addresses;
duplicate appearances of an address must get the same answer.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.2, Construction 7.23, pp. 233–234; §6.1.1, Definition 6.2, p. 169. Vadhan reuses one
function on seed restrictions. Here the address tuple is fixed publicly and the table is chosen
uniformly, with no circuit assumption. -/
def words (a : I → K) : Finset (I → Bool) := univ.image (fun t : K → Bool ↦ t ∘ a)

/-- **Exact consistency advantage over independent responses.** On finitely many
public query slots let the address list cover every used key. Extra unused keys can have
arbitrary independent bits. A response word is possible precisely if it is constant on
equal addresses. Each possible word admits every unused table, and exactly one used
table. The best acceptance event for a uniform shared table versus iid fair responses
is consistency: its advantage is one minus the ratio of the two support sizes. This
compares the conditional distributions given the addresses, not a fixed hidden function.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.2, Construction 7.23, pp. 233–234; §6.1.1, Definition 6.2, p. 169. Vadhan's design
construction uses one fixed function to answer all restrictions. The shared-random-table fiber
count and unrestricted distinguishing optimum are proved here. -/
theorem optimal {U : Type*} [Fintype U] [DecidableEq U] (a : I → K) (onto : Function.Surjective a) :
    let S := words a; let C : ℝ := 2^Fintype.card K; let M : ℝ := 2^Fintype.card I
    let gap := fun T : Finset (I → Bool) ↦ ((T ∩ S).card:ℝ)/C-(T.card:ℝ)/M
    (∀ y,y ∈ S ↔ ∀ i j,a i=a j → y i=y j) ∧
      (∀ y,#{t : (K → Bool) × (U → Bool) | t.1 ∘ a=y}=
        if y ∈ S then 2^Fintype.card U else 0) ∧
      (∀ T,|gap T| ≤ 1-C/M) ∧ gap S=1-C/M := by
  classical
  intro S C M gap
  have inj : Function.Injective (fun t : K → Bool ↦ t ∘ a) := by
    intro t u h; funext k; obtain ⟨i,rfl⟩ := onto k; exact congrFun h i
  have size : S.card=2^Fintype.card K := by
    dsimp [S,words]; rw [card_image_of_injective _ inj]; simp [Fintype.card_pi]
  have allsize : Fintype.card (I → Bool)=2^Fintype.card I := by simp [Fintype.card_pi]
  have sc : (S.card:ℝ)=C := by dsimp only [C]; exact_mod_cast size
  have mc : (Fintype.card (I → Bool):ℝ)=M := by dsimp only [M]; exact_mod_cast allsize
  have cp : 0<C := by dsimp [C]; positivity
  have mp : 0<M := by dsimp [M]; positivity
  have cm : C ≤ M := by rw [← sc,← mc]; exact_mod_cast card_le_univ S
  refine ⟨?_,?_,?_,?_⟩
  · intro y; constructor
    · intro h; obtain ⟨t,_,rfl⟩ := mem_image.mp h; intro i j eq; simp [Function.comp,eq]
    · intro eq; let t := fun k ↦ y (onto k).choose
      exact mem_image.mpr ⟨t,mem_univ _,funext fun i ↦ eq _ i (onto (a i)).choose_spec⟩
  · intro y; rw [card_filter,Fintype.sum_prod_type]; by_cases h : y ∈ S
    · obtain ⟨v,_,e⟩ := mem_image.mp h; have uniq (t : K → Bool) : t ∘ a=y ↔ t=v := by
        rw [← e]; exact inj.eq_iff
      simp [h,uniq,Fintype.card_pi]
    · have no t : t ∘ a ≠ y := fun e ↦ h (mem_image.mpr ⟨t,mem_univ _,e⟩); simp [h,no]
  · intro T; let A : ℝ := (T ∩ S).card; let B : ℝ := (T \ S).card
    have aa : 0 ≤ A := Nat.cast_nonneg _; have bb : 0 ≤ B := Nat.cast_nonneg _
    have ax : A ≤ C := by
      rw [← sc]; dsimp only [A]
      exact_mod_cast card_le_card (inter_subset_right (s₁ := T) (s₂ := S))
    have bx : B ≤ M-C := by
      have sub : T \ S ⊆ univ \ S := fun i hi ↦
        mem_sdiff.mpr ⟨mem_univ i,(mem_sdiff.mp hi).2⟩
      have d := card_le_card sub; rw [card_sdiff_of_subset (subset_univ _),card_univ] at d
      rw [← sc,← mc,← Nat.cast_sub (card_le_univ S)]; dsimp only [B]; exact_mod_cast d
    have parts : (T.card:ℝ)=A+B := by
      dsimp only [A,B]; exact_mod_cast (card_inter_add_card_sdiff T S).symm
    dsimp only [gap]; change |A/C-T.card/M| ≤ _; rw [parts,abs_le]
    constructor <;> apply (le_of_sub_nonneg ?_) <;>
      apply (nonneg_of_mul_nonneg_right (a := C*M) ?_ (mul_pos cp mp)) <;>
      field_simp <;> nlinarith [mul_nonneg (sub_nonneg.mpr ax) (sub_nonneg.mpr cm),
        mul_nonneg bb cp.le,
        mul_nonneg aa (sub_nonneg.mpr cm),mul_nonneg (sub_nonneg.mpr bx) cp.le]
  · dsimp [gap]; rw [inter_self,sc,div_self cp.ne']

end MathlibExt.Probability.SharedLookupConsistencyGap
