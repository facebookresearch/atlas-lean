/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.ShapleyValue
public import Mathlib.Data.Set.Card

@[expose] public section

namespace MathlibExt.Economics.FirmWorkerGameWanted

open MathlibExt.GameTheory.ShapleyValue

/-- **The firm–worker transferable-utility game.** There are `n ≥ 1` identical workers,
production `F(j)` is positive and strictly increasing for `0 ≤ j ≤ n`, and the common
outside wage `w` is nonnegative. Strict concavity on the integer employment domain means
that the marginal products `F(j + 1) - F(j)` strictly decrease for `0 ≤ j < n`.

Players are `Option (Fin n)`: `none` is the firm and `some i` is worker `i`. For every
coalition `S`, let `k` be the number of its workers. Its worth is `F(k)` if it contains
the firm, and `k * w` otherwise. In particular, the firm alone has worth `F(0)` and
the empty coalition has worth zero. Values of `F` outside `{0, …, n}` are unused.

Source: B. Brügemann, P. Gautier and G. Menzio, "Intra firm bargaining and Shapley values",
Review of Economic Studies 86(2):564–592 (2019), https://doi.org/10.1093/restud/rdy015,
§2.1 (production and workers’ outside payoffs, p. 568).
Brügemann, Gautier and Menzio (§2.1, p. 568) impose the production assumptions at every
nonnegative employment level; this game uses only levels from zero through `n`. -/
def_wanted firmWorkerGame (n : ℕ) (hn : 1 ≤ n) (F : ℕ → ℝ)
    (hFpos : ∀ j ∈ Set.Icc 0 n, 0 < F j)
    (hFmono : StrictMonoOn F (Set.Icc 0 n))
    (hFconcave : StrictAntiOn (fun j : ℕ => F (j + 1) - F j) (Set.Ico 0 n))
    (w : ℝ) (hw : 0 ≤ w) :
    { v : CoopGame (Option (Fin n)) //
      ∀ S : Set (Option (Fin n)),
        let k := (Option.some ⁻¹' S).ncard
        (none ∈ S → v.charFun S = F k) ∧
          (none ∉ S → v.charFun S = (k : ℝ) * w) }

end MathlibExt.Economics.FirmWorkerGameWanted
