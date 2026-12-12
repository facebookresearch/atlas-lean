/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ForcingInputIdentifiability

/-! Tests for `Domains.Biology.Dynamics.ForcingInputIdentifiability`.

* An injective coefficient map makes every coordinate globally identifiable, and so, through
  `LocallyIdentifiableValue.of_globally`, locally identifiable: nothing is lost in passing from
  the parameter to the coefficients.
* A constant coefficient map with a non-constant value does not: every parameter sits in one
  fibre, so the coefficients say nothing about the coordinate.
* The constant map on `ℤ` with `v θ = θ` also witnesses that `LocallyIdentifiableValue` is the
  finite-fibre form rather than the source's Definition 2: its one fibre carries every integer.
* `Refines` transports both notions along `id`, the sharpest refinement there is.
-/

namespace Domains.Biology.Dynamics.ForcingInputIdentifiability

section Tests

/-- An injective coefficient map identifies every coordinate globally. -/
example {Θ C V ι : Type*} {c : Θ → C} {v : Θ → ι → V} (hc : Function.Injective c) (k : ι) :
    GloballyIdentifiableValue c v k :=
  fun _ _ h => by rw [hc h]

/-- Hence it identifies every coordinate locally too. -/
example {Θ C V ι : Type*} {c : Θ → C} {v : Θ → ι → V} (hc : Function.Injective c) (k : ι) :
    LocallyIdentifiableValue c v k :=
  LocallyIdentifiableValue.of_globally fun _ _ h => by rw [hc h]

/-- A constant coefficient map on `ℤ` whose value is the parameter identifies nothing globally. -/
example : ¬ GloballyIdentifiableValue (fun _ : ℤ => (0 : ℕ)) (fun (θ : ℤ) (_ : Unit) => θ) () := by
  intro h
  exact absurd (h 0 1 rfl) (by decide)

/-- The same map is not locally identifiable in the finite-fibre sense either: its one fibre
carries every integer. This is the probe separating this form from the source's Definition 2. -/
example : ¬ LocallyIdentifiableValue (fun _ : ℤ => (0 : ℕ)) (fun (θ : ℤ) (_ : Unit) => θ) () := by
  intro h
  have : (Set.univ : Set ℤ).Finite := by
    refine Set.Finite.subset (h 0) ?_
    intro w _
    exact ⟨w, rfl, rfl⟩
  exact absurd this Set.infinite_univ

/-- Identity refines every coefficient map, so both notions transport along it. -/
example {Θ C V ι : Type*} {c : Θ → C} {v : Θ → ι → V} {k : ι}
    (hid : GloballyIdentifiableValue c v k) : GloballyIdentifiableValue c v k :=
  hid.of_refines (refines_refl c)

end Tests

end Domains.Biology.Dynamics.ForcingInputIdentifiability
