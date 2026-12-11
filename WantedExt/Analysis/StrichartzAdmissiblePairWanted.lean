/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.ENNReal.Inv

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ENNReal

namespace StrichartzAdmissiblePairWanted

/-- **σ-admissible and sharp σ-admissible exponent pairs.** Let `σ > 0` be a real
number and `q r : ℝ≥0∞`. The pair `(q, r)` is `σ`-admissible when `2 ≤ q`,
`2 ≤ r`, `1 / q + ENNReal.ofReal σ / r ≤ ENNReal.ofReal σ / 2`, and
`¬ (q = 2 ∧ r = ⊤ ∧ σ = 1)`; it is sharp `σ`-admissible when the same holds
with equality `1 / q + ENNReal.ofReal σ / r = ENNReal.ofReal σ / 2` in place of
the inequality. A pair that is `σ`-admissible but not sharp is non-sharp.
Division is extended-nonnegative-real division, so `x / ⊤ = 0`
(`ENNReal.div_top`), which is the convention `1 / ∞ = 0`. Since a sharp pair is
a `σ`-admissible pair with equality, the exclusion `(q, r, σ) ≠ (2, ∞, 1)`
applies to sharp pairs as well. `P.1` is the `σ`-admissibility predicate and
`P.2` is the sharp `σ`-admissibility predicate. When `1 < σ` and the supplied
exponents are the endpoint pair `q = 2`,
`r = ENNReal.ofReal (2 * σ / (σ - 1))`, `P.2` holds: the endpoint pair is sharp
`σ`-admissible. The standard specializations hold with the exponent bounds
retained: sharp Schrödinger (`σ = d / 2`, `1 ≤ d`):
`2 / q + ENNReal.ofReal d / r = ENNReal.ofReal d / 2` with
`¬ (q = 2 ∧ r = ⊤ ∧ d = 2)`; wave (`σ = (d - 1) / 2`, `2 ≤ d`):
`2 / q + ENNReal.ofReal (d - 1) / r ≤ ENNReal.ofReal (d - 1) / 2` with
`¬ (q = 2 ∧ r = ⊤ ∧ d = 3)`; sharp Airy (`σ = 1 / 3`):
`3 / q + 1 / r = 1 / 2`, where the `σ = 1` exclusion is vacuous since
`1 / 3 ≠ 1`.

Source: M. Keel and T. Tao, *Endpoint Strichartz estimates*, Amer. J. Math.
120(5) (1998), 955–980, §1, (1.4), https://doi.org/10.1353/ajm.1998.0039. -/
public def_wanted strichartzAdmissible (σ : ℝ) (hσ : 0 < σ) (q r : ℝ≥0∞) :
    { P : Prop × Prop //
      (P.1 ↔ 2 ≤ q ∧ 2 ≤ r ∧
        1 / q + ENNReal.ofReal σ / r ≤ ENNReal.ofReal σ / 2 ∧
        ¬ (q = 2 ∧ r = ⊤ ∧ σ = 1)) ∧
      (P.2 ↔ 2 ≤ q ∧ 2 ≤ r ∧
        1 / q + ENNReal.ofReal σ / r = ENNReal.ofReal σ / 2 ∧
        ¬ (q = 2 ∧ r = ⊤ ∧ σ = 1)) ∧
      (1 < σ → q = 2 → r = ENNReal.ofReal (2 * σ / (σ - 1)) → P.2) ∧
      (∀ d : ℕ, 1 ≤ d → σ = (d : ℝ) / 2 →
        (P.2 ↔ 2 ≤ q ∧ 2 ≤ r ∧
          2 / q + ENNReal.ofReal (d : ℝ) / r = ENNReal.ofReal (d : ℝ) / 2 ∧
          ¬ (q = 2 ∧ r = ⊤ ∧ d = 2))) ∧
      (∀ d : ℕ, 2 ≤ d → σ = ((d : ℝ) - 1) / 2 →
        (P.1 ↔ 2 ≤ q ∧ 2 ≤ r ∧
          2 / q + ENNReal.ofReal ((d : ℝ) - 1) / r ≤
            ENNReal.ofReal ((d : ℝ) - 1) / 2 ∧
          ¬ (q = 2 ∧ r = ⊤ ∧ d = 3))) ∧
      (σ = (1 / 3 : ℝ) → (P.2 ↔ 2 ≤ q ∧ 2 ≤ r ∧ 3 / q + 1 / r = 1 / 2)) }

end StrichartzAdmissiblePairWanted
