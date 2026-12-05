/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Fan tightness of C_p(X) and the weak sequence selection property (Milestone Problem 15.3)

B. Tsaban, Selection principles in mathematics: A milestone of open problems, Problem 15.3
(Scheepers, A sequential property of `C_p(X)` and a covering property of Hurewicz, Problem 1): does
countable fan tightness of `C_p(X)` imply the weak sequence selection property?

This module re-exports the proved statement from
`MathlibExt.Topology.FanTightnessNotWeakSSPAMR134Problem0040`, along with its other imports
`Batteries.Util.ProofWanted` and `WantedExt.Topology.SelectionPrinciplesShared`.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Topology.SelectionPrinciplesShared
public import MathlibExt.Topology.FanTightnessNotWeakSSPAMR134Problem0040

/-!
Source: B. Tsaban, Selection principles in mathematics: A milestone of open problems, Note di
Matematica 22 (2003/2004), arXiv:math/0312182, Problem 15.3 (M. Scheepers, Proc. Amer. Math. Soc.
125 (1997), Problem 1). UnsolvedMath record UM-00800668 (`AMR-134-0040`), dataset
ulamai/UnsolvedMath v1.8.0.

Following the source's convention (Section 2.3), `X` ranges over sets of reals. `C_p(X)` is the set
of continuous real functions on `X` with the pointwise topology. Countable fan tightness is the
source's Section 15 definition (at every point). The sequence selection property asks, for every
sequence of sequences `(f^n_k)_k` in `C_p(X)` converging to `𝟎`, for indices `k_n` with `f^n_{k_n} →
𝟎`; the weak version only asks that `𝟎` be in the closure of `{f^n_{k_n} : n}`.
-/
