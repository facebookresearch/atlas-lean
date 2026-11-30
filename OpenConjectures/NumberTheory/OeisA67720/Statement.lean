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
Adapted from epoch-research/LeanOpenProblems, google-deepmind/formal-conjectures.
Immutable upstream URLs and hashes are recorded in provenance/open-conjectures.json.
The formal-math port converts theorem targets to propositions and adapts APIs.
ATLAS restores original notices and maps adapter imports; original licenses are in
OpenConjectures/LICENSES/.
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

/-
Copyright (c) 2026 Epoch AI
MIT License; original terms are retained in OpenConjectures/LICENSES/LeanOpenProblems.txt.
-/

/-
Copyright 2026 The Formal Conjectures Authors.
Apache License, Version 2.0; original third-party terms are retained in
OpenConjectures/LICENSES/LeanOpenProblems.txt.
-/

/-
OeisA67720: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
Historical source status: open; source adequacy: needs_review.
These labels are retained from the source snapshot, not independently reverified.
-/


module


public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.Algebra.SkewPolynomial.Basic
public import Mathlib.AlgebraicTopology.DoldKan.Decomposition
public import Mathlib.AlgebraicTopology.SimplicialObject.Split
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs
@[expose] public section













open Nat

namespace OpenConjectures.NumberTheory.OeisA67720





def a (k : ℕ) : Prop :=
  φ (k ^ 2 + 1) = k * φ (k + 1)

set_option linter.unusedVariables false in


def prime_add_one_of_a {k : ℕ} (h : a k) (hne : k ≠ 8) : Prop := (k + 1).Prime

end OpenConjectures.NumberTheory.OeisA67720
