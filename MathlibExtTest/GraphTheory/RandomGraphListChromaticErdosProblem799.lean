/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.RandomGraphListChromaticErdosProblem799
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.NormNum

/-!
# Tests for sublinear list chromatic numbers

The limit theorem gives an eventual ninety-percent proportion of graphs whose list
chromatic number is at most one tenth of the vertex count. It also implies that the
complementary proportion tends to zero for every positive linear bound.
-/

@[expose] public section

namespace MathlibExtTest.GraphTheory.RandomGraphListChromaticErdosProblem799

open Filter MathlibExt.GraphTheory.RandomGraphListChromaticErdosProblem799Wanted

example : ∃ N : ℕ, ∀ n ≥ N, (9 / 10 : ℝ) < smallListChromaticProportion (1 / 10) n := by
  have h := listChromaticNumberSublinearAlmostAll_holds (1 / 10) (by norm_num)
  exact eventually_atTop.mp (h.eventually (Ioi_mem_nhds (by norm_num)))

example {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => 1 - smallListChromaticProportion ε n) atTop (nhds 0) := by
  simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).sub
    (listChromaticNumberSublinearAlmostAll_holds ε hε)

end MathlibExtTest.GraphTheory.RandomGraphListChromaticErdosProblem799
