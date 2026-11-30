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

/- # Green Problem 9(iii): Roth numbers in F_5^n -/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import MathlibExt.Combinatorics.AP.Basic

@[expose] public section

section
variable {α : Type*} [AddCommMonoid α]

open Classical in
/--
Define the largest possible size of a subset of a finset `s` that does not contain
any non-trivial `k`-term arithmetic progression.
-/
noncomputable def Finset.maxAPFreeCard (k : ℕ) (s : Finset α) : ℕ :=
  (s.powerset.filter fun t : Finset α ↦ (t : Set α).IsAPOfLengthFree k).sup Finset.card

end

-- Inlined helpers from formal-conjectures
-- `FormalConjecturesForMathlib/Analysis/Asymptotics/Basic.lean` @67338a15;
-- dependency of the ported statement, not part of it.
section

/-- `g ≪ f` means `g = O(f)` along `atTop`, for functions `ℕ → ℝ`. -/
notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

end

/-!
# Green's Open Problem 9

References:
- [Gr24] [Green, Ben. "100 open problems."
(2024).](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.9)
- [BlSi20] Bloom, Thomas F., and Olof Sisask. "Breaking the logarithmic barrier in Roth's theorem on
  arithmetic progressions." arXiv preprint arXiv:2007.03528 (2020).
-/

open Filter

namespace OpenConjectures.Combinatorics.GreenProblem9PartIii

/-! Source record `LOP-GreenProblem9PartIii`, ported from LeanOpenProblems
(fc100open:Sources/GreensOpenProblems/9.lean; isolated 1 file(s)) with theorem-to-def conversion
only. -/

/--
The quantity $r_k(N)$, defined as the size of the largest subset of $\{1, \dots, N\}$ without
non-trivial $k$-term arithmetic progressions.
-/
noncomputable def r (k N : ℕ) : ℕ := (Finset.Icc 1 N).maxAPFreeCard k

/--
Problem 9 (iii): is $r_4(\mathbf{F}_5^n) \ll N^{1-c}$, where $N=5^n$?
-/
@[nolint defsWithUnderscore]
def green_9_iii : Prop :=
  ∃ c > (0 : ℝ), (fun (n : ℕ) ↦ ((Finset.univ : Finset (Fin n → ZMod 5)).maxAPFreeCard 4 : ℝ))
      ≪ fun (n : ℕ) ↦ ((5 : ℝ) ^ n) ^ (1 - c)

end OpenConjectures.Combinatorics.GreenProblem9PartIii
