/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.ProliferationCounterexamples
import Mathlib.Tactic.NormNum

/-!
# Tests for the fixation times on two small graphs

* The paw graph has degrees `3, 2, 2, 1`, and its pendant vertex `3` is adjacent only to `0`.
* On the path `0 - 1 - 2` with `r = 2`, the fixation times from a leaf under Bernoulli
  proliferation with `p = 1/40` and `p = 1/20` differ by `185/14 - 2780/211 = 115/2954`.
-/

namespace DomainsTest.Biology.Ecology.ProliferationCounterexamples

open Finset Domains.Biology.Ecology.ProliferationProcess
open Domains.Biology.Ecology.ProliferationCounterexamples

example : pawGraph.degree 0 = 3 ∧ pawGraph.degree 1 = 2 ∧ pawGraph.degree 2 = 2 ∧
    pawGraph.degree 3 = 1 := by
  decide

example : pawGraph.neighborFinset 3 = {0} := by decide

example : fixationTime (bernoulliMatrix (SimpleGraph.starGraph (1 : Fin 3)) 2 (1 / 20)) {0} -
    fixationTime (bernoulliMatrix (SimpleGraph.starGraph (1 : Fin 3)) 2 (1 / 40)) {0} =
      115 / 2954 := by
  obtain ⟨h1, h2, -⟩ := fixationTime_path_increasing
  rw [h1, h2]
  norm_num

end DomainsTest.Biology.Ecology.ProliferationCounterexamples
