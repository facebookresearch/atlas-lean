/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The optimal paper Moebius band

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Geometry.OptimalMoebius` —
annals_optimal_moebius (manifest `manifests/problems/annals_optimal_moebius.toml`, rev 1,
submitter Thomas Browning, Katerina Hristova, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: inlined any `LeanEval` helper modules, placed the
declarations in the `MathlibExt.Geometry.OptimalMoebiusWanted` namespace, turned the
`@[eval_problem]` theorem `theorem_1_1` into a proved `theorem` (with no `EvalTools.Markers`
or `Batteries.Util.ProofWanted` marker), moved the definitions `unitStrip`, `period`,
`fundamentalDomain` and `IsMoebiusEmbedding` unchanged into
`MathlibExt/Geometry/OptimalMoebius/Defs.lean`, and proved `theorem_1_1` from the modules under
`MathlibExt/Geometry/OptimalMoebius/`. Mathematical
statements are unchanged. Source: R. E. Schwartz, `The optimal paper Moebius band`, Annals of Math, 201 (1) 2025. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2025-201-1-OptimalMoebius.lean
-/
module

public import MathlibExt.Geometry.OptimalMoebius.Defs
public import MathlibExt.Geometry.OptimalMoebius.Foliation
public import MathlibExt.Geometry.OptimalMoebius.LemmaG
public import MathlibExt.Geometry.OptimalMoebius.LemmaT
public import MathlibExt.Geometry.OptimalMoebius.DGBendSet

@[expose] public section

namespace MathlibExt.Geometry.OptimalMoebiusWanted
/-!
# Main Statement from The optimal paper Moebius band

We prove the main result of R. E. Schwartz, `The optimal paper Moebius band`,
Annals of Math, 201 (1) 2025: a smooth embedded paper Moebius band has aspect ratio greater than
$\sqrt{3}$. The definitions in the statement are in
`MathlibExt.Geometry.OptimalMoebius.Defs`.
-/

set_option autoImplicit false

namespace OptimalMoebius

open Topology ContDiff

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **Schwartz's optimal paper Moebius band theorem.** Let $a > 0$. If
$f : \mathbb{R}^2 \to \mathbb{R}^3$ is a Moebius embedding of aspect ratio $a$, then
$a > \sqrt{3}$. That is, a smooth embedded paper Moebius band has aspect ratio greater
than $\sqrt{3}$.

Source: R. E. Schwartz, `The optimal paper Moebius band`, Annals of Math, 201 (1) 2025. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2025-201-1-OptimalMoebius.lean Via leanprover/lean-eval@38361be, problem `annals_optimal_moebius`.
-/
public theorem theorem_1_1 (a : ℝ) (ha : a > 0) (f : ℝ² → ℝ³) (hf : IsMoebiusEmbedding a f) :
    a > √3 := by
  have hfc : ContinuousOn f unitStrip := hf.smooth.continuousOn
  obtain ⟨U, H1, H2, H3, hUo, hUg, hUne⟩ := hf.exists_bendSet ha
  obtain ⟨s, hsL, hsa, hR⟩ := MathlibExt.Geometry.OptimalMoebius.exists_lipschitz_ruling_family
    ha hfc hf.periodic H1 H2 H3 hUo hUg hUne
  have hv : ∀ c, f !₂[1, c + s c / 2] ≠ f !₂[0, c - s c / 2] := by
    intro c h
    have := hf.norm_ruling_sq (hR c)
    rw [h, sub_self, norm_zero] at this
    nlinarith [sq_nonneg (c + s c / 2 - (c - s c / 2))]
  obtain ⟨y₀, y₁, z₀, z₁, hT, hB, h1, h2, h3, h4, -, -, hperp, hmeet⟩ :=
    MathlibExt.Geometry.OptimalMoebius.exists_perpendicular_meeting_rulings ha hfc hf.periodic
      hsL hsa hR hv
  exact MathlibExt.Geometry.OptimalMoebius.lemmaG ha hf hT hB h1 h2 h3 h4 hperp hmeet

end OptimalMoebius

end MathlibExt.Geometry.OptimalMoebiusWanted
