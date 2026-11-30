/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice above covers ATLAS integration changes.
Original upstream code retains its original license notices below.
-/

/-
Material declarations and proofs are traced to the immutable upstream files in
provenance/open-conjectures.json. ATLAS adds notices and omits non-license source
prose; source declarations and proofs are unchanged. Historical source labels
below are retained from the source snapshot, not independently reverified.
-/

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/- Historical source status: open; source adequacy: source_faithful. -/

/- Author: @toskua; automated assistance -/



module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.MvPolynomial.Basic

@[expose] public section

namespace OpenConjectures.Geometry.AtiyahSutcliffeLinearIndependence

open MvPolynomial

noncomputable section


abbrev Point := EuclideanSpace ℝ (Fin 3)






def directionLift (v : Point) : ℂ × ℂ :=
  if ‖v‖ - v 2 = 0 then
    (1, 0)
  else
    (((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) / (‖v‖ - v 2 : ℝ), 1)


def linearFactor (zw : ℂ × ℂ) : MvPolynomial (Fin 2) ℂ :=
  C zw.1 * X 0 - C zw.2 * X 1


def pointPolynomial {n : ℕ} (x : Fin n → Point) (i : Fin n) :
    MvPolynomial (Fin 2) ℂ :=
  ∏ j ∈ Finset.univ.erase i, linearFactor (directionLift (x j - x i))


theorem directionLift_northPole :
    directionLift (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = (1, 0) := by
  simp [directionLift]


theorem directionLift_xAxis :
    directionLift (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = (1, 1) := by
  simp [directionLift]


theorem linearFactor_directionLift_ne_zero (v : Point) :
    linearFactor (directionLift v) ≠ 0 := by
  rw [directionLift]
  split
  · intro h
    have := congrArg (·.coeff (Finsupp.single 0 1)) h
    simp [linearFactor, coeff_X] at this
  · intro h
    have := congrArg (·.coeff (Finsupp.single 1 1)) h
    simp [linearFactor, coeff_X, Finsupp.single_eq_single_iff] at this


theorem onePoint_polynomial (x : Fin 1 → Point) : pointPolynomial x 0 = 1 := by
  simp [pointPolynomial]



def conjecture : Prop :=
  ∀ (n : ℕ) (x : Fin n → Point), Function.Injective x →
    LinearIndependent ℂ (pointPolynomial x)

end

end OpenConjectures.Geometry.AtiyahSutcliffeLinearIndependence
