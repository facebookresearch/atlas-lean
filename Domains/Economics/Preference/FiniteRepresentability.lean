/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Preference.UtilityRepresentation

@[expose] public section

/-!
# Recognizing finite preferences from a numerical representation

The starting point is a binary relation, not a `Preference`: a relation with a cycle
must be a possible input to the characterization. The positive direction uses the existing
weak lower-contour ranks, including alternatives tied with the one being ranked.

Source: Levin and Milgrom, *Introduction to Choice Theory* (September 2004), §§2, 4,
Definitions 1, 2 and 5 and Proposition 3; Yildiz, *Decision Theory*, MIT 14.12 (Fall 2012),
§2.1, Theorem 2.1.
-/

namespace MathlibExt.Economics

/-- On a finite set a raw relation has a real-valued ordinal representation if and only if it
is complete and transitive. No nonemptiness or separation of distinct alternatives is needed. -/
theorem PreferenceRelation.exists_utility_iff {X : Type*} [Finite X] (R : X → X → Prop) :
    (∃ u : X → ℝ, ∀ x y, R x y ↔ u y ≤ u x) ↔
      (∀ x y, R x y ∨ R y x) ∧ (∀ x y z, R x y → R y z → R x z) := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨fun x y => ?_, fun x y z hxy hyz => ?_⟩
    · exact (le_total (u y) (u x)).imp (hu x y).2 (hu y x).2
    · exact (hu x z).2 (((hu y z).1 hyz).trans ((hu x y).1 hxy))
  · rintro ⟨hcomp, htrans⟩
    let P : Preference X := ⟨R, hcomp, fun {x y z} => htrans x y z⟩
    exact ⟨fun x => (P.lowerContourCount x : ℝ), P.represents_lowerContourCount⟩

/-- With a representing utility, strict preference is strict inequality, even if distinct
alternatives can be indifferent (Levin and Milgrom, §§2, 4). -/
theorem Preference.Represents.strictPref_iff_lt {X : Type*} {P : Preference X} {u : X → ℝ}
    (hu : P.Represents u) (x y : X) : P.StrictPref x y ↔ u y < u x := by
  change (P.R x y ∧ ¬ P.R y x) ↔ _
  rw [hu x y, hu y x, lt_iff_le_not_ge]

/-- If `u` represents `P`, alternatives `x` and `y` are indifferent under `P` if and only if
`u x = u y`. The alternatives need not be equal. -/
theorem Preference.Represents.indiff_iff_eq {X : Type*} {P : Preference X} {u : X → ℝ}
    (hu : P.Represents u) (x y : X) : P.Indiff x y ↔ u x = u y := by
  change (P.R x y ∧ P.R y x) ↔ _
  rw [hu x y, hu y x]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

end MathlibExt.Economics
