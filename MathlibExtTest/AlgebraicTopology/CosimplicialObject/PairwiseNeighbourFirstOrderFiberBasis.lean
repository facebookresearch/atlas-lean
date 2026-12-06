/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourFirstOrderFiberBasis

/-!
The simplex map `[4] → [2]` with vertex values `(1, 1, 1, 2, 2)` omits vertex zero.
Its fiber representatives are vertices 0 and 3. The kernel generators at vertices 1
and 2 have no representative term, while the generator at vertex 4 is `d₄ − d₃`.
-/

noncomputable section

open CategoryTheory PairwiseNeighbour
open scoped Simplicial

namespace PairwiseNeighbourFirstOrderFiberBasisTest

private abbrev Source := ⦋4⦌
private abbrev Target := ⦋2⦌

private def collapse : Source ⟶ Target := SimplexCategory.mkHom
  ⟨fun v ↦ if v.val < 3 then 1 else 2, by
    intro a b hab
    change a.val ≤ b.val at hab
    change (if a.val < 3 then (1 : Fin 3) else 2) ≤ (if b.val < 3 then 1 else 2)
    split_ifs with ha hb hb
    · exact le_rfl
    · decide
    · omega
    · exact le_rfl⟩

private def representative (v : Fin 3) : Fin 5 := if v = 2 then 3 else 0

private theorem sameFiber (v : Fin 5) :
    collapse.toOrderHom (representative (collapse.toOrderHom v)) = collapse.toOrderHom v := by
  fin_cases v <;> decide

private theorem anchored : representative (collapse.toOrderHom 0) = 0 := by decide

private abbrev Index := NonrepresentativeBlock collapse representative
private def first : Index := ⟨0, by decide⟩
private def second : Index := ⟨1, by decide⟩
private def last : Index := ⟨3, by decide⟩

private abbrev Vec := (Fin 4 × Unit) →₀ ℤ
private abbrev Kernel := LinearMap.ker (rebaseLinear ℤ Unit collapse)
private def coordinates : ((Index × Unit) →₀ ℤ) ≃ₗ[ℤ] Kernel :=
  fiberKernelEquiv ℤ Unit collapse representative sameFiber anchored

private abbrev d (v : Fin 5) : Vec := displacementVector ℤ Unit Source v ()

example : ¬ Function.Injective collapse.toOrderHom := by
  intro h
  have hf : collapse.toOrderHom 1 = collapse.toOrderHom 2 := rfl
  exact (by decide : (1 : Fin 5) ≠ 2) (h hf)

example : (0 : Fin 3) ∉ Set.range collapse.toOrderHom := by
  rintro ⟨v, hv⟩
  fin_cases v <;> exact (by decide : ¬ _) hv

example : (coordinates (Finsupp.single (first, ()) 1)).val = d 1 := by
  have h := fiberKernelEquiv_single ℤ Unit collapse representative sameFiber anchored first () 1
  change (coordinates (Finsupp.single (first, ()) 1)).val = (1 : ℤ) • (d 1 - (0 : Vec)) at h
  rw [sub_zero, one_smul] at h
  exact h

example : (coordinates (Finsupp.single (second, ()) 1)).val = d 2 := by
  have h := fiberKernelEquiv_single ℤ Unit collapse representative sameFiber anchored second () 1
  change (coordinates (Finsupp.single (second, ()) 1)).val = (1 : ℤ) • (d 2 - (0 : Vec)) at h
  rw [sub_zero, one_smul] at h
  exact h

example : (coordinates (Finsupp.single (last, ()) 1)).val = d 4 - d 3 := by
  have h := fiberKernelEquiv_single ℤ Unit collapse representative sameFiber anchored last () 1
  change (coordinates (Finsupp.single (last, ()) 1)).val = (1 : ℤ) • (d 4 - d 3) at h
  rw [one_smul] at h
  exact h

private theorem rebase_first : rebaseLinear ℤ Unit collapse (d 1) = 0 := by
  have h := rebaseLinear_displacementVector ℤ Unit collapse (1 : Fin 5) ()
  exact h.trans (sub_self _)

private theorem rebase_second : rebaseLinear ℤ Unit collapse (d 2) = 0 := by
  have h := rebaseLinear_displacementVector ℤ Unit collapse (2 : Fin 5) ()
  exact h.trans (sub_self _)

private theorem rebase_last_difference : rebaseLinear ℤ Unit collapse (d 4 - d 3) = 0 := by
  have h₃ := rebaseLinear_displacementVector ℤ Unit collapse (3 : Fin 5) ()
  have h₄ := rebaseLinear_displacementVector ℤ Unit collapse (4 : Fin 5) ()
  rw [map_sub, h₃, h₄]
  exact sub_self _

example : rebaseLinear ℤ Unit collapse (d 3) =
    displacementVector ℤ Unit Target 2 () - displacementVector ℤ Unit Target 1 () :=
  rebaseLinear_displacementVector ℤ Unit collapse 3 ()

private def sample : Kernel :=
  ⟨(5 : ℤ) • d 1 + (2 : ℤ) • d 2 + (-3 : ℤ) • (d 4 - d 3), by
    apply LinearMap.mem_ker.mpr
    simp only [map_add, map_smul]
    rw [rebase_first, rebase_second, rebase_last_difference]
    simp⟩

example : coordinates.symm sample (first, ()) = 5 ∧
    coordinates.symm sample (second, ()) = 2 ∧ coordinates.symm sample (last, ()) = -3 := by
  have h₀ := fiberKernelEquiv_symm_apply ℤ Unit collapse representative sameFiber anchored
    sample first ()
  have h₁ := fiberKernelEquiv_symm_apply ℤ Unit collapse representative sameFiber anchored
    sample second ()
  have h₃ := fiberKernelEquiv_symm_apply ℤ Unit collapse representative sameFiber anchored
    sample last ()
  change coordinates.symm sample (first, ()) = _ at h₀
  change coordinates.symm sample (second, ()) = _ at h₁
  change coordinates.symm sample (last, ()) = _ at h₃
  rw [h₀, h₁, h₃]
  change (sample.val (0, ()) = 5) ∧ (sample.val (1, ()) = 2) ∧ (sample.val (3, ()) = -3)
  have d₁ : d 1 = Finsupp.single ((0 : Fin 4), ()) (1 : ℤ) := rfl
  have d₂ : d 2 = Finsupp.single ((1 : Fin 4), ()) (1 : ℤ) := rfl
  have d₃ : d 3 = Finsupp.single ((2 : Fin 4), ()) (1 : ℤ) := rfl
  have d₄ : d 4 = Finsupp.single ((3 : Fin 4), ()) (1 : ℤ) := rfl
  simp only [sample]
  rw [d₁, d₂, d₃, d₄]
  simp

end PairwiseNeighbourFirstOrderFiberBasisTest
