/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic

/-!
# Two syndromes for restricted transpositions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4, pp. 133–134; §5.1.3, polynomial codes over fields, pp. 139–140.
Vadhan studies ordinary substitution distance and finite-field codes. The two weighted checks and
restricted transposition decoder are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.QuadraticSwapLocationSyndromes
open Finset
variable {I F : Type*} [Fintype I] [DecidableEq I] [Field F]

/-- **Weighted field check.** Multiply each field symbol by its position weight and add.
Two checks below use first powers and squares of the position labels. They are stored for
the original word and compared against checks of the transposed observation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4, pp. 133–134; §5.1.3, polynomial codes over fields, pp. 139–140.
Vadhan uses finite fields for polynomial codes. This positional moment sum is local and does not
assume a Reed–Solomon code. -/
def checkSum (a x : I → F) := ∑ i,a i*x i

/-- **Syndrome of a transposition.** For a finite word over a field, swapping two positions
changes a weighted check by the product of the label difference and the oppositely oriented value
difference. In particular the all-ones check does not detect any swap, and even a nonconstant
check cannot detect a swap of equal symbols.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4, pp. 133–134; §5.1.3, polynomial codes over fields, pp. 139–140. The
source counts changed positions. This exact field-valued change for a prescribed swap is derived
here. -/
theorem delta (a x : I → F) (i j : I) :
    checkSum a (x ∘ Equiv.swap i j) - checkSum a x = (a i-a j)*(x j-x i) := by
  classical
  by_cases eq : i=j
  · simp [eq]
  · let U := (univ.erase i).erase j
    have split (g : I → F) : (∑ k,g k) = (∑ k ∈ U,g k)+g j+g i := by
      rw [sum_erase_add _ _ (by simp [Ne.symm eq]),sum_erase_add _ _ (mem_univ i)]
    have out : (∑ k ∈ U,a k*x (Equiv.swap i j k)) = ∑ k ∈ U,a k*x k := by
      apply sum_congr rfl; intro k h; rw [Equiv.swap_apply_of_ne_of_ne
        (ne_of_mem_erase (mem_of_mem_erase h)) (ne_of_mem_erase h)]
    unfold checkSum; simp only [Function.comp_apply]; rw [split,split (fun k ↦ a k*x k),out]
    simp only [Equiv.swap_apply_left,Equiv.swap_apply_right]; ring

/-- **Correction when admissible pair sums identify the location.** Use an oriented list
of allowed swaps on a finite word over a field, with injective position labels and unique
label sums among listed pairs. Swapping unequal symbols at two distinct positions gives a
nonzero first syndrome. The quadratic syndrome divided by it is exactly the sum of the two
position labels: any listed pair with that sum is the true pair, and swapping it back recovers
the original word. No primality or odd-characteristic assumption is needed beyond the stated
field and the explicit separation hypotheses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4, pp. 133–134; §5.1.3, polynomial codes over fields, pp. 139–140.
Vadhan describes field-based codes for a different error model. This two-check decoder is derived
for an allowed transposition list. -/
theorem locate (a x : I → F) (inj : Function.Injective a) (E : Finset (I × I))
    (separate : Set.InjOn (fun u : I × I ↦ a u.1+a u.2) E) (i j : I) (allow : (i,j) ∈ E)
    (distinct : i ≠ j) (changeVal : x i ≠ x j) :
    let y := x ∘ Equiv.swap i j
    let u := checkSum a y-checkSum a x
    let c := fun k ↦ (a k)^2
    let v := checkSum c y-checkSum c x
    u ≠ 0 ∧ v/u=a i+a j ∧ ∀ k ∈ E, a k.1+a k.2=v/u → k=(i,j) ∧ y ∘ Equiv.swap k.1 k.2=x := by
  intro y u c v
  have f : u=(a i-a j)*(x j-x i) := delta ..
  have g : v=((a i)^2-(a j)^2)*(x j-x i) := delta c x i j
  have nz : u ≠ 0 :=
    f ▸ mul_ne_zero (sub_ne_zero.mpr (inj.ne distinct)) (sub_ne_zero.mpr changeVal.symm)
  have rat : v/u=a i+a j := (div_eq_iff nz).mpr (by rw [f,g]; ring)
  refine ⟨nz,rat,?_⟩; intro k hk sum
  have eq : k=(i,j) := separate hk allow (sum.trans rat)
  refine ⟨eq,?_⟩; subst k; funext t; simp [y]

end MathlibExt.InformationTheory.QuadraticSwapLocationSyndromes
