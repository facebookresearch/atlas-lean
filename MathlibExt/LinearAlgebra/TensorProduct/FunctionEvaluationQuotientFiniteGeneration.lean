/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationQuotient
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Detecting finite generation by tensor evaluation with quotient coefficients

Index the full function algebra by the elements of the ideal `I`. The function `i ↦ i`
takes values in `I`. If its class vanishes in the quotient by the extended ideal, a single
finite expression for this function specializes to an expression for every element of `I`.
-/

@[expose] public section

noncomputable section

namespace Subalgebra

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- For scalar functions indexed by the elements of `I`, simultaneous evaluation with
`R ⧸ I` coefficients is injective exactly when `I` is finitely generated. -/
theorem tensorEvalPi_top_quotient_injective_iff_fg :
    Function.Injective ((⊤ : Subalgebra R (I → R)).tensorEvalPi (R ⧸ I)) ↔ I.FG := by
  constructor
  · intro hinj
    let S : Subalgebra R (I → R) := ⊤
    let u : S := ⟨Subtype.val, trivial⟩
    have hu := (S.tensorEvalPi_quotient_injective_iff I).mp hinj u (fun i ↦ i.property)
    change u ∈ Submodule.span S ((algebraMap R S) '' (I : Set R)) at hu
    obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun (R := S)).mp hu
    refine ⟨t, le_antisymm (Ideal.span_le.mpr ht) ?_⟩
    intro r hr
    let ev := (Pi.evalAlgHom R (fun _ : I ↦ R) ⟨r, hr⟩).comp S.val
    have he := congrArg ev hc
    simp only [smul_eq_mul, map_sum, map_mul, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply] at he
    change ∑ j : t, ev (c j) * (j : R) = r at he
    rw [← he]
    apply Submodule.sum_mem
    intro j _
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span j.property)
  · exact tensorEvalPi_top_quotient_injective_of_fg I

end Subalgebra
