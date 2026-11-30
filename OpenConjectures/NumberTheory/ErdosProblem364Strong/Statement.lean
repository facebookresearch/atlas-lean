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
Copyright 2025 The Formal Conjectures Authors.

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

/- # Erdos Problem 364 (strong gap form) -/
module


public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Basic.Real.Basic
public import MathlibExt.NumberTheory.KFull
@[expose] public section

/-!
# Erdős Problem 364

*Reference:* [erdosproblems.com/364](https://www.erdosproblems.com/364)
-/

open Nat

namespace OpenConjectures.NumberTheory.ErdosProblem364Strong

/-! Source record `LOP-ErdosProblem364Strong`, ported from LeanOpenProblems (erdos:Sources/364.lean;
isolated 1 file(s)) with theorem-to-def conversion only. -/

set_option linter.unusedVariables false in
/--
Erdős [Er76d] conjectured a stronger statement: if $n_k$ is the $k$th powerful number,
then $n_{k+2} - n_k > n_k^c$ for some constant $c > 0$.

[Er76d] Erdős, P., Problems and results on number theoretic properties of consecutive integers and
related questions. Proceedings of the Fifth Manitoba Conference on Numerical Mathematics (Univ.
Manitoba, Winnipeg, Man., 1975) (1976), 25-44.

Powerful numbers are `Nat.IsKFull 2` (positive convention: excludes `0`, includes `1`).
-/
def strong : Prop := ∃ (c : ℝ) (h : c > 0), ∀ (k : ℕ),
    Nat.nth (Nat.IsKFull 2) (k + 2) - Nat.nth (Nat.IsKFull 2) k >
      (Nat.nth (Nat.IsKFull 2) k : ℝ) ^ c

end OpenConjectures.NumberTheory.ErdosProblem364Strong
