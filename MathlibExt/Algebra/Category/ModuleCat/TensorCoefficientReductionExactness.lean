/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.CoefficientQuotientNaturality
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Actual right-exact coefficient reduction rows in the native module category

The original coefficient inclusion and quotient give a native tensor row
M tensor K → M tensor N → M tensor N/K. Native right exactness computes
the actual kernel of the last map as the original coefficient inclusion
image. The last map is surjective, while the first map is allowed to lose
monicity. This distinction is essential for the nonflat client.

The row has a genuine induced End square from the original End on M;
the operator maps retain their native actual tensor values.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe uR vM vN

namespace MathlibExt.TensorCoefficientQuotient

variable {R : Type uR} [CommRing R]
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {N : Type vN} [AddCommGroup N] [Module R N]

/-- **The original coefficient reduction row is an actual native short complex.**
The maps are \(1_M\otimes\iota_K\) and \(1_M\otimes\pi_K\) in
\(M\otimes K\to M\otimes N\to M\otimes(N/K)\).

**Context.** The carrier height is \(\max(v_M,v_N)\), retaining
independent ring/module universes. The coefficient subtype and quotient
maps are the original native linear maps; no monicity is assumed.

Source: derived here. -/
def reductionShortComplex (M : Type vM) [AddCommGroup M] [Module R M] (K : Submodule R N) :
    ShortComplex (ModuleCat.{max vM vN} R) :=
  ShortComplex.mk (ModuleCat.ofHom (K.subtype.lTensor M))
    (ModuleCat.ofHom (K.mkQ.lTensor M)) (by
      apply ModuleCat.hom_ext
      apply TensorProduct.ext
      apply LinearMap.ext
      intro m
      apply LinearMap.ext
      intro k
      change m ⊗ₜ[R] Submodule.Quotient.mk (k : N) = 0
      have hk : (Submodule.Quotient.mk (k : N) : N ⧸ K) = 0 :=
        (Submodule.Quotient.mk_eq_zero K).mpr k.property
      rw [hk, TensorProduct.tmul_zero])

/-- **The actual coefficient reduction kernel is the original tensor inclusion image.**
One has \(\ker(1_M\otimes\pi_K)=J_K\).

**Context.** Native tensor right exactness applies to the actual
coefficient subtype/quotient pair. It makes no injectivity claim for the tensor inclusion.

Source: derived here. -/
theorem reductionShortComplex_kernel (K : Submodule R N) :
    LinearMap.ker (reductionShortComplex M K).g.hom = coefficientRange M K :=
  TensorProduct.lTensor_mkQ M K

/-- **The actual native coefficient reduction row is exact.**
The original pair \(M\otimes K\to M\otimes N\to M\otimes(N/K)\) is exact at its middle.

**Context.** Native module-category exactness is the actual equality
between the first map's range and the second map's kernel, proved by tensor right exactness.

Source: derived here. -/
theorem reductionShortComplex_exact (K : Submodule R N) : (reductionShortComplex M K).Exact := by
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  exact (reductionShortComplex_kernel (M := M) K).symm

/-- **The actual last tensor coefficient reduction map is an epimorphism.**
The original map \(1_M\otimes\pi_K\) is surjective and therefore epi.

**Context.** The original coefficient quotient is surjective and
native tensoring preserves that surjectivity without any flatness premise.

Source: derived here. -/
instance reductionShortComplex_epi_g (K : Submodule R N) : Epi (reductionShortComplex M K).g :=
  (ModuleCat.epi_iff_surjective _).mpr (LinearMap.lTensor_surjective M K.mkQ_surjective)

/-- **The actual original End induces a native endomorphism of the reduction row.**
The three components are \(e_K,e_N,e_{N/K}\) on the original tensor modules.

**Context.** Native tensor interchange supplies both actual squares;
no duplicated endomorphism complex or expected row endomorphism is prescribed.

Source: derived here. -/
def reductionShortComplexEnd (e : Module.End R M) (K : Submodule R N) :
    reductionShortComplex M K ⟶ reductionShortComplex M K where
  τ₁ := ModuleCat.ofHom (e.rTensor K)
  τ₂ := ModuleCat.ofHom (e.rTensor N)
  τ₃ := ModuleCat.ofHom (e.rTensor (N ⧸ K))
  comm₁₂ := by
    apply ModuleCat.hom_ext
    exact (tensorEnd_coefficientInclusion_square e K).symm
  comm₂₃ := by
    apply ModuleCat.hom_ext
    have h : (e.rTensor (N ⧸ K)).comp (K.mkQ.lTensor M) =
        (K.mkQ.lTensor M).comp (e.rTensor N) := by
      rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
    exact h.symm

end MathlibExt.TensorCoefficientQuotient
