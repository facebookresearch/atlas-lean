/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.LocalOrientationAt
import Mathlib.Topology.Covering.AddCircle

/-! # Germ transport for the circle covering and for a fold of the line -/

noncomputable section

open CategoryTheory Topology Set Filter AlgebraicTopology
open scoped Topology

namespace LocalOrientationGermTest

private abbrev E := EuclideanSpace ℝ (Fin 1)

private abbrev line := TopCat.of E
private abbrev circle := TopCat.of (AddCircle (1 : ℝ))
private def coordinate : E ≃ₜ ℝ := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toHomeomorph
private def project (v : E) : circle := (coordinate v : ℝ)
private def origin : E := coordinate.symm 0

private lemma sheet : IsLocalHomeomorph project :=
  (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).comp coordinate.isLocalHomeomorph

private def overOrigin :
    LocalOrientationAt 1 line origin ≃ LocalOrientationAt 1 circle (project origin) :=
  LocalOrientationAt.transport (X := line) (Y := circle) project origin sheet.isLocalHomeomorphOn
    isClosed_singleton isClosed_singleton 1

-- The projection cannot give a map of the global punctured pairs: the point over 1
-- is different from the point over 0, but they have the same image in the circle.
-- Nevertheless its germ carries the two distinct integral generators to opposite generators.
example : (∃ v : E, v ≠ origin ∧ project v = project origin) ∧
    ∃ a b : LocalOrientationAt 1 line origin, a ≠ b ∧
      overOrigin b = (overOrigin a).opposite := by
  constructor
  · refine ⟨coordinate.symm 1, fun h => ?_, ?_⟩
    · have h' := congrArg coordinate h; norm_num [origin] at h'
    · simp [origin, project]
  · obtain ⟨hc, hop⟩ := LocalOrientationAt.two_choices (M := line) 1 origin
    obtain ⟨a, b, hab, _⟩ := Nat.card_eq_two_iff.mp hc
    refine ⟨a, b, hab, ?_⟩; rw [(hop a b).mp hab.symm]
    exact LocalOrientationAt.transport_opposite (Y := circle) project _ _ _ a

-- The identity and absolute value agree near 1, although the latter folds away from 1.
-- After identifying abs(1) with 1, its germ acts as the identity on *every* local class.
example (G : AddCommGrpCat.{0}) (n : ℕ) :
    ∃ (hf : IsLocalHomeomorphOn (abs : ℝ → ℝ) {1}),
      LocalHomologyGerm.transport G n (X := TopCat.of ℝ) (Y := TopCat.of ℝ) abs 1 hf
        isClosed_singleton isClosed_singleton ≪≫
        eqToIso (congrArg (localSingularHomology G n (TopCat.of ℝ)) abs_one) = Iso.refl _ := by
  have he : (abs : ℝ → ℝ) =ᶠ[𝓝 1] id := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hx using abs_of_pos hx
  have hf : IsLocalHomeomorphOn (abs : ℝ → ℝ) {1} := by
    apply IsLocalHomeomorphOn.mk
    rintro x (rfl : x = (1 : ℝ))
    let e := OpenPartialHomeomorph.ofSet (Ioi (0 : ℝ)) isOpen_Ioi
    exact ⟨e, zero_lt_one, fun _ hx => abs_of_pos hx⟩
  refine ⟨hf, ?_⟩
  exact (LocalHomologyGerm.transport_congr G n (X := TopCat.of ℝ) (Y := TopCat.of ℝ) 1 hf
    (Homeomorph.refl ℝ).isLocalHomeomorph.isLocalHomeomorphOn he isClosed_singleton
    isClosed_singleton).trans (LocalHomologyGerm.transport_id G n _ _)

-- At an isolated point of a zero-manifold the fiber still has two orientations.
example : Nat.card (LocalOrientationAt 0 (TopCat.of (EuclideanSpace ℝ (Fin 0))) 0) = 2 :=
  (LocalOrientationAt.two_choices 0 0).1

end LocalOrientationGermTest
