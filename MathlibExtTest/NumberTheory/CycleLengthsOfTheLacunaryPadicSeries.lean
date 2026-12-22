/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CycleLengthsOfTheLacunaryPadicSeries

open MetaMathlibExt

example (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) (hx : x ≠ 0) :
    (conradLacunaryMap p x - x).valuation = 1 + p * x.valuation := by
  simpa using ((lacunary_padic_cycle_lengths p).2.2.2.1 x hx 1 (by decide)).2
