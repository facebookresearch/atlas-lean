/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Category.ModuleCat.NonflatTensorBocksteinCoefficients
public import MathlibExtTest.Algebra.Category.ModuleCat.NonflatZ8LayerBocksteinFirstBoundary
public import MathlibExt.CategoryTheory.Preadditive.EndHomBocksteinSectionObstruction

/-!
# A genuine nonsplit intrinsic tensor layer with nonflat coefficient

The original regular target is tensored with Z/8 and carries the actual
image of its scalar-two End value. Its original graded layer has the native
Bockstein boundary in scalar two. The actual tensor-unit chart intertwines
this End value with the published primary End on Z/8, so a zero intrinsic
boundary would force the known nonzero original boundary to be zero.

The intrinsic boundary is therefore nonzero, and the actual graded short
exact sequence has no right section. This supplies a genuine nonsplit,
nonflat example without assuming nonsplitting or coefficient exactness.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped ModuleCat.UniverseTensor
open MathlibExt.EndHom MathlibExt.EndHomLayerBockstein
open MathlibExt.EndHomTensorCoefficient

namespace MathlibExtTest.NonflatTensorBocksteinNonsplit

open NonflatZ8LayerBocksteinData NonflatTensorBocksteinCoefficients

/-- **The first intrinsic tensor Bockstein boundary is genuinely nonzero.**
For \(e_8=(\operatorname{tensorRight}N_8)(e)\), the actual boundary
\(\delta_{U,e_8,0,2}\) is nonzero.

**Context.** The actual endpoint chart \(\mathbb Z\otimes N_8\cong N_8\)
intertwines \(e_8\) with the published primary End \(p\). Its earned graded
sequence isomorphism would transport a zero source boundary to the published
nonzero \(\delta_{U,p,0,2}\), which is a contradiction.

Source: derived here. -/
theorem first_intrinsic_native_boundary_nonzero :
    nativeConnecting U (tensorTargetEnd V regularPrimary) 0 (2 : ℤ) ≠ 0 := by
  intro hδ
  exact NonflatZ8LayerBocksteinFirstBoundary.first_native_boundary_nonzero
    (nativeConnecting_zero_target_of_endpointIso (regularTensorChart V)
      (tensorTargetEnd V regularPrimary) primary first_tensor_primary_intertwines 0 2 hδ)

/-- **The first intrinsic tensor coordinate boundary is also nonzero.**
The original concrete map \(\partial_{U,e_8,0,2}\) is nonzero
in its actual scalar-kernel and left range-quotient charts.

**Context.** Both native coordinate charts are original isomorphisms;
the actual native boundary, not a prescribed comparison, is already proved nonzero.

Source: derived here. -/
theorem first_intrinsic_coordinate_boundary_nonzero :
    connectingCoordinates U (tensorTargetEnd V regularPrimary) 0 (2 : ℤ) ≠ 0 := by
  intro hδ
  exact first_intrinsic_native_boundary_nonzero
    ((connectingCoordinates_zero_iff (tensorTargetEnd V regularPrimary) 0 (2 : ℤ)).mp hδ)

/-- **The actual first intrinsic tensor short exact sequence has no right section.**
For \(S_0=S_{U,e_8,0}\), there exists no original module map
\(s:S_0.X_3\to S_0.X_2\) with \(s\gg S_0.g=1\).

**Context.** The native boundary is proved nonzero from the published
actual Z/8 lift and the earned tensor endpoint chart. A genuine right
section would kill that original boundary by integer linearity.

Source: derived here. -/
theorem first_intrinsic_layer_has_no_rightSection :
    ¬ ∃ s : (kernelLayerRangeSequence U (tensorTargetEnd V regularPrimary) 0).X₃ ⟶
        (kernelLayerRangeSequence U (tensorTargetEnd V regularPrimary) 0).X₂,
      s ≫ (kernelLayerRangeSequence U (tensorTargetEnd V regularPrimary) 0).g = 𝟙 _ :=
  no_rightSection_of_native_boundary_nonzero _ _ _ first_intrinsic_native_boundary_nonzero

/-- **The actual tensor example combines nonflatness, short exactness and nonsplitting.**
The coefficient \(N_8\) is nonflat, while the intrinsic actual
\(S_0\) is short exact and admits no right section.

**Context.** The short exactness is the original intrinsic End-Hom
range/kernel theorem; it is not inferred by tensoring an earlier exact row.

Source: derived here. -/
theorem genuine_nonflat_nonsplit_tensor_layer :
    (¬ Module.Flat ℤ A) ∧
      (kernelLayerRangeSequence U (tensorTargetEnd V regularPrimary) 0).ShortExact ∧
      (¬ ∃ s : (kernelLayerRangeSequence U (tensorTargetEnd V regularPrimary) 0).X₃ ⟶
          (kernelLayerRangeSequence U (tensorTargetEnd V regularPrimary) 0).X₂,
        s ≫ (kernelLayerRangeSequence U (tensorTargetEnd V regularPrimary) 0).g = 𝟙 _) :=
  ⟨coefficient_not_flat, kernelLayerRangeSequence_shortExact _ _,
    first_intrinsic_layer_has_no_rightSection⟩

end MathlibExtTest.NonflatTensorBocksteinNonsplit
