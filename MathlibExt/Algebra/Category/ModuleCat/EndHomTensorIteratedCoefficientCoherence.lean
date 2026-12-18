/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.EndHomTensorBocksteinNaturality

/-!
# Actual iterated tensor-coefficient coherence for graded End-Hom boundaries

Tensoring the original target with N tensor Q has the actual native
associator chart to tensoring first with N and then with Q. Native naturality
intertwines the direct and iterated actual tensor End values. The chart
therefore earns an isomorphism of their intrinsic graded short exact rows.

The original native Bockstein maps retain the actual endpoint square, and
zero of either boundary is equivalent to zero of the other. This uses the
native associator and constructed inverse row maps, without a flatness or
expected boundary-comparison premise.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped ModuleCat.UniverseTensor

universe uR vM

namespace MathlibExt.EndHomTensorCoefficient

variable {R : Type uR} [CommRing R] {X Y N Q : ModuleCat.{max uR vM} R}

/-- **The actual iterated coefficient tensor endpoint chart.**
The original chart is
\(a_{Y,N,Q}:Y\otimes_R(N\otimes_R Q)\cong(Y\otimes_R N)\otimes_R Q\).

**Context.** This is the component of the native tensor-right
composition isomorphism, retaining the normalized module carrier universe
and the original associator inverse; no expected endpoint chart is supplied.

Source: derived here. -/
def iteratedCoefficientEndpointIso (Y N Q : ModuleCat.{max uR vM} R) :
    (tensorRight (N ⊗ Q)).obj Y ≅ (tensorRight Q).obj ((tensorRight N).obj Y) :=
  (tensorRightTensor N Q).app Y

/-- **Native associator naturality intertwines the actual direct and iterated End values.**
For the original \(e\in\operatorname{End}(Y)\), one has
\(e_{N\otimes Q}\gg a=a\gg(e_N)_Q\).

**Context.** The direct and iterated End values are actual native
tensor-functor images of the same original End element. Naturality of the
native tensor-right composition isomorphism proves their endpoint square.

Source: derived here. -/
theorem iteratedCoefficientEnd_intertwines (e : End Y) :
    (tensorTargetEnd (N ⊗ Q) e).asHom ≫ (iteratedCoefficientEndpointIso Y N Q).hom =
      (iteratedCoefficientEndpointIso Y N Q).hom ≫
        (tensorTargetEnd Q (tensorTargetEnd N e)).asHom :=
  (tensorRightTensor N Q).hom.naturality e.asHom

/-- **The actual tensor associator earns an intrinsic graded-row isomorphism.**
For every \(n\), the original graded sequences for \(e_{N\otimes Q}\)
and \((e_N)_Q\) are isomorphic by the actual endpoint chart.

**Context.** The original Hom source is \(X\), and both actual row
inverse equations come from the native associator and its inverse. No
flatness, exact-tensor assumption or expected row isomorphism is an input.

Source: derived here. -/
def iteratedCoefficientKernelLayerIso (e : End Y) (n : ℕ) :
    EndHom.kernelLayerRangeSequence X (tensorTargetEnd (N ⊗ Q) e) n ≅
      EndHom.kernelLayerRangeSequence X (tensorTargetEnd Q (tensorTargetEnd N e)) n :=
  EndHom.endpointKernelLayerIso (iteratedCoefficientEndpointIso Y N Q)
    (tensorTargetEnd (N ⊗ Q) e) (tensorTargetEnd Q (tensorTargetEnd N e))
    (iteratedCoefficientEnd_intertwines e) n

/-- **The actual direct and iterated native boundaries satisfy their original endpoint square.**
One has \(\delta_{N\otimes Q}\gg C_a=K_a\gg\delta_{N,Q}\),
where \(K_a,C_a\) are the actual native scalar-kernel and scalar-cokernel maps.

**Context.** The original Hom-congruence square comes from the
native associator endpoint chart. The existing native scalar snake inputs
are retained, and only their actual four-row morphism is constructed.

Source: derived here. -/
theorem nativeBockstein_iteratedCoefficient_naturality (e : End Y) (n : ℕ) (z : ℤ) :
    let L := (CategoryTheory.Linear.homCongr ℤ (Iso.refl X)
      (iteratedCoefficientEndpointIso Y N Q)).toLinearMap
    let hL := EndHom.endpointOperatorSquare (X := X)
      (iteratedCoefficientEndpointIso Y N Q) (tensorTargetEnd (N ⊗ Q) e)
      (tensorTargetEnd Q (tensorTargetEnd N e)) (iteratedCoefficientEnd_intertwines e)
    let f := EndHomLayerBockstein.operatorSquareSnakeMap
      (tensorTargetEnd (N ⊗ Q) e) (tensorTargetEnd Q (tensorTargetEnd N e)) L hL n z
    EndHomLayerBockstein.nativeConnecting X (tensorTargetEnd (N ⊗ Q) e) n z ≫ f.f₃.τ₁ =
      f.f₀.τ₃ ≫ EndHomLayerBockstein.nativeConnecting X
        (tensorTargetEnd Q (tensorTargetEnd N e)) n z :=
  EndHomLayerBockstein.nativeConnecting_operatorSquare_naturality _ _ _ _ n z

/-- **Actual iterated tensor coherence preserves and reflects zero of the original boundary.**
For every \(n,z\), one has
\(\delta_{X,e_{N\otimes Q},n,z}=0\iff\delta_{X,(e_N)_Q,n,z}=0\).

**Context.** The native associator intertwines the direct and iterated
actual End values, and its inverse supplies the reverse actual square.
The earned row and native-kernel isomorphisms reflect zero; no desired
boundary isomorphism or coefficient flatness is a premise.

Source: derived here. -/
theorem nativeBockstein_iteratedCoefficient_zero_iff (e : End Y) (n : ℕ) (z : ℤ) :
    EndHomLayerBockstein.nativeConnecting X (tensorTargetEnd (N ⊗ Q) e) n z = 0 ↔
      EndHomLayerBockstein.nativeConnecting X
        (tensorTargetEnd Q (tensorTargetEnd N e)) n z = 0 := by
  constructor
  · exact EndHomLayerBockstein.nativeConnecting_zero_target_of_endpointIso
      (iteratedCoefficientEndpointIso Y N Q) _ _ (iteratedCoefficientEnd_intertwines e) n z
  · exact EndHomLayerBockstein.nativeConnecting_zero_target_of_endpointIso
      (iteratedCoefficientEndpointIso Y N Q).symm _ _
      (EndHom.inverse_endpoint_intertwining (iteratedCoefficientEndpointIso Y N Q)
        _ _ (iteratedCoefficientEnd_intertwines e)) n z

end MathlibExt.EndHomTensorCoefficient
