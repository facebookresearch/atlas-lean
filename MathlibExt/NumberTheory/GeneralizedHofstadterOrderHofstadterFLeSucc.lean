/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedHofstadterOrder
import MathlibExt.NumberTheory.GeneralizedHofstadterGaloisInsertion

/-!
# Pointwise order of generalized Hofstadter functions

For every `k ≥ 1` and natural number `n`, this module proves `F_k(n) ≤ F_{k+1}(n)`
by specializing the comparison of iterates to one iteration.

Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3
(arXiv:2410.00529; TeX source read for the definitions), Theorem 1.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Pointwise order of the generalized Hofstadter functions.** For every $k \ge 1$ and every
natural number $n$, the generalized Hofstadter functions satisfy $F_k(n) \le F_{k+1}(n)$.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Theorem 1 (`jis-2026-26.3.3-thm-1`). -/
public theorem hofstadterF_le_succ {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    hofstadterF k n ≤ hofstadterF (k + 1) n
    := by
  simpa only [Function.iterate_one] using hofstadterF_iterate_le_succ hk 1 n

end

end MetaMathlibExt
