/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Relativity.TwistorIncidenceMemProjTwistorIffTwistorForm

/-! # Tests for the sign of the twistor form

These examples use the projective sign criterion on twistors with all coordinates nonzero.
They check positive and negative real twistor forms and a null form obtained by cancellation.

Sources: R. Penrose, *Twistor algebra*, Journal of Mathematical Physics 8 (1967), 345–366;
R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2: Spinor and Twistor Methods in
Space-Time Geometry*, Cambridge University Press, 1986, Chapter 6; S. A. Huggett and K. P. Tod,
*An Introduction to Twistor Theory*, 2nd edition, Cambridge University Press, 1994;
M. Atiyah, M. Dunajski and L. J. Mason, *Twistor theory at fifty: from contour integrals to
twistor strings*, Proceedings of the Royal Society A 473 (2017), 20170530, Section 2.1,
eq. (2.7) (the incidence relation); M. Dunajski, *Twistor theory and differential equations*,
Journal of Physics A 42 (2009), 404004, eq. (1.4).
-/

@[expose] public section

namespace MathlibExtTest.Physics.TwistorIncidenceMemProjTwistorIffTwistorForm

open WantedExt.Physics

example :
    Projectivization.mk ℂ (![1, 1, 1, 1] : Fin 4 → ℂ)
      (by simp [funext_iff, Fin.forall_fin_succ]) ∈ projTwistorPlus := by
  apply (mem_projTwistor_iff_twistorForm _ _).1.mpr
  simp [twistorForm, twistorOmega, twistorPi, Fin.sum_univ_two]

example :
    Projectivization.mk ℂ (![1, 1, 1, -1] : Fin 4 → ℂ)
      (by simp [funext_iff, Fin.forall_fin_succ]) ∈ projTwistorNull := by
  apply (mem_projTwistor_iff_twistorForm _ _).2.1.mpr
  simp [twistorForm, twistorOmega, twistorPi, Fin.sum_univ_two]

example :
    Projectivization.mk ℂ (![1, 1, -1, -1] : Fin 4 → ℂ)
      (by simp [funext_iff, Fin.forall_fin_succ]) ∈ projTwistorMinus := by
  apply (mem_projTwistor_iff_twistorForm _ _).2.2.mpr
  simp [twistorForm, twistorOmega, twistorPi, Fin.sum_univ_two]

end MathlibExtTest.Physics.TwistorIncidenceMemProjTwistorIffTwistorForm
