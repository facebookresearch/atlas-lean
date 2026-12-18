/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.IntegralTwoArrowOperatorDiagram

/-!
# The actual native limit of the integral two-arrow diagram is zero

The cone equations for zero and the monic multiplication-by-two arrow
force both actual limit projections to vanish. Native limit extensionality
then proves that the original limit object itself is zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.IntegralTwoArrowOperator

open CategoryTheory CategoryTheory.Limits

/-- **The one projection of the original finite limit is zero.**
For \(F=(\mathbb Z\overset{0,2}{\rightrightarrows}\mathbb Z)\), the left
cone equation is \(\pi_0\,0=\pi_1\), so the actual \(\pi_1\) vanishes.

Source: derived here.
-/
theorem original_limit_projection_one_zero :
    limit.π twoArrowDiagram WalkingParallelPair.one = 0 := by
  simpa [twoArrowDiagram] using (limit.w twoArrowDiagram WalkingParallelPairHom.left).symm

/-- **The zero projection of the original finite limit is zero.**
For the same \(F\), the right cone equation gives \(\pi_0 t=\pi_1=0\).
The actual monicity of \(t(r)=2r\) yields \(\pi_0=0\), without changing the carrier.

Source: derived here.
-/
theorem original_limit_projection_zero_zero :
    limit.π twoArrowDiagram WalkingParallelPair.zero = 0 := by
  letI : Mono two := two_mono
  apply (cancel_mono two).mp
  simpa [twoArrowDiagram, original_limit_projection_one_zero] using
    limit.w twoArrowDiagram WalkingParallelPairHom.right

/-- **The actual original finite limit object is zero.**
For \(F\) above, both native projections vanish; native limit extensionality
proves \(\mathrm{id}_{\lim F}=0\), hence \(\operatorname{IsZero}(\lim F)\).

Source: derived here.
-/
theorem original_limit_isZero : IsZero (limit twoArrowDiagram) := by
  apply IsZero.iff_id_eq_zero.mpr
  apply limit.hom_ext
  intro j
  cases j
  · simpa only [Category.id_comp, zero_comp] using original_limit_projection_zero_zero
  · simpa only [Category.id_comp, zero_comp] using original_limit_projection_one_zero

/-- **Every original compatible integral cone has zero components.**
For a cone \(s\) to the original finite diagram, its native map to \(\lim F\)
is zero. The cone components \(s_j=(s\to\lim F)\pi_j\) therefore vanish.

Source: derived here.
-/
theorem original_cone_components_zero (s : Cone twoArrowDiagram) (j : WalkingParallelPair) :
    s.π.app j = 0 := by
  have hs : limit.lift twoArrowDiagram s = 0 := original_limit_isZero.eq_of_tgt _ _
  rw [← limit.lift_π twoArrowDiagram s j, hs, zero_comp]

end MathlibExtTest.IntegralTwoArrowOperator
