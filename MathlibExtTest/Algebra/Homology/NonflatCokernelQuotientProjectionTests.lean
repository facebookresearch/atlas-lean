/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.NonflatCokernelComparisonKernelContrastTests
public import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# Original quotient projection normalization for a genuinely nonflat coefficient

For the actual integral ×2 map f and E=extendScalars(ℤ→ZMod2), native
cokernelComparison is invertible although E(f) is not mono. Its projection
characteristic sends the original native class of y in coker(Ef) to E(πf)(y).
The source and target native ModuleCat range-quotient charts retain these same
original classes; no expected target cokernel model is assumed. The nonzero
tensor witness therefore coexists with a genuine cokernel comparison isomorphism.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.NonflatCokernelQuotientProjection

open MathlibExtTest.NonflatCokernelComparisonKernelContrast
open MathlibExtTest.SourceReindexNonflatCoefficientBoundary

/-- **The actual native cokernel comparison has the original projection characteristic.**
For f=×2,E and original y∈E(ℤ), native π(Ef) followed by κ equals
E(πf), so the original projection class reads to that exact E quotient
image. This is a native characteristic on the same original objects, not
an expected comparison or replacement model premise.

Source: derived here.
-/
theorem original_projection_comparison (y : E.obj (ModuleCat.of ℤ ℤ)) :
    cokernelComparison f E (cokernel.π (E.map f) y) = E.map (cokernel.π f) y :=
  congrArg (fun h => h y) (π_comp_cokernelComparison f E)

/-- **The actual source cokernel has its native original range-quotient chart.**
For E(f), native ModuleCat.cokernelIsoRangeQuotient identifies coker(Ef)
with E(ℤ)/range(Ef), retaining its actual original projection. No computation
of an expected target coker or abstract isomorphism outcome is supplied.

Source: derived here.
-/
abbrev sourceChart := ModuleCat.cokernelIsoRangeQuotient (E.map f)

/-- **The actual source chart reads the original projected element as its own quotient class.**
For y∈E(ℤ), sourceChart(π(Ef)(y))=[y] in the native quotient by
range(Ef). This is the original ModuleCat projection characteristic, preserving
its coefficient carrier and requiring no exactness of the nonflat E.

Source: derived here.
-/
theorem sourceChart_projection_mk (y : E.obj (ModuleCat.of ℤ ℤ)) :
    sourceChart.hom (cokernel.π (E.map f) y) = Submodule.Quotient.mk y :=
  congrArg (fun h => h y) (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom (E.map f))

/-- **The actual comparison under the native source chart reads original quotient representatives.**
For y, inverse sourceChart applied to [y] is original π(Ef)(y), and
κ then reads E(πf)(y). Original chart inverse/projection characteristics and
native comparison naturality give the formula without a desired quotient model,
expected coefficient kernel outcome or target exactness assumption.

Source: derived here.
-/
theorem comparison_sourceChart_inverse_mk (y : E.obj (ModuleCat.of ℤ ℤ)) :
    cokernelComparison f E (sourceChart.inv (Submodule.Quotient.mk y)) =
      E.map (cokernel.π f) y := by
  have h := congrArg (fun h => h y)
    (ModuleCat.range_mkQ_cokernelIsoRangeQuotient_inv (E.map f))
  rw [h]
  exact original_projection_comparison y

/-- **The native comparison isomorphism and original nonzero kernel witness both retain their values.**
For the actual z=1⊗1, z≠0 and E(f)(z)=0, while κ remains invertible.
Its original source-chart class [z] maps to E(πf)(z) by the preceding
reader formula. No zero/nonzero quotient outcome beyond these actual native
values is assumed from nonflatness or an expected target model.

Source: derived here.
-/
theorem actual_nonflat_witness_and_native_cokernel_reader :
    z ≠ 0 ∧ E.map f z = 0 ∧
      cokernelComparison f E (sourceChart.inv (Submodule.Quotient.mk z)) =
        E.map (cokernel.π f) z :=
  ⟨z_ne_zero, extend_u_z_zero, comparison_sourceChart_inverse_mk z⟩

end MathlibExtTest.NonflatCokernelQuotientProjection
