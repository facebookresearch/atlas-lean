/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Relativity.TwistorIncidenceTwistorIncidentSmulIffAndProjTwistorIncident

/-! # Tests for incidence as a relation between `ℂ𝕄` and `ℙ𝕋`

These examples use the scaling invariance of incidence on a twistor with all coordinates
nonzero. They check incidence is preserved by a nonzero scaling, transport incidence from a
twistor to its projective point, and compose two scalings.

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

namespace MathlibExtTest.Physics.TwistorIncidenceTwistorIncidentSmulIffAndProjTwistorIncident

open WantedExt.Physics

private theorem base_incident :
    TwistorIncident !![1, 2; 3, 4] ![3 * Complex.I, 7 * Complex.I, 1, 1] := by
  simp only [TwistorIncident, twistorOmega, twistorPi]
  ext i
  fin_cases i <;> simp <;> ring

private theorem twistor_ne_zero :
    ![3 * Complex.I, 7 * Complex.I, 1, 1] ≠ (0 : Fin 4 → ℂ) := by
  simp [funext_iff, Fin.forall_fin_succ]

example :
    TwistorIncident !![1, 2; 3, 4]
      ((2 : ℂ) • ![3 * Complex.I, 7 * Complex.I, 1, 1]) :=
  (twistorIncident_smul_iff_and_projTwistorIncident.1 _ 2 _ (by norm_num)).mpr
    base_incident

example :
    ProjTwistorIncident !![1, 2; 3, 4]
      (Projectivization.mk ℂ ![3 * Complex.I, 7 * Complex.I, 1, 1]
        twistor_ne_zero) :=
  (twistorIncident_smul_iff_and_projTwistorIncident.2 _ _ _).mpr base_incident

example :
    TwistorIncident !![1, 2; 3, 4]
      ((2 : ℂ) • (2 : ℂ) • ![3 * Complex.I, 7 * Complex.I, 1, 1]) :=
  (twistorIncident_smul_iff_and_projTwistorIncident.1 _ 2 _ (by norm_num)).mpr
    ((twistorIncident_smul_iff_and_projTwistorIncident.1 _ 2 _ (by norm_num)).mpr
      base_incident)

end MathlibExtTest.Physics.TwistorIncidenceTwistorIncidentSmulIffAndProjTwistorIncident
