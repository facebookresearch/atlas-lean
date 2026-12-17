/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Chemistry.Amounts.MolarMassComposition

/-! # Relative volatility of a binary mixture -/

namespace WantedExt.Chemistry

open Chemistry.Amounts

/-- For nonnegative component amounts `liquid` and `vapor`, indexed by `Fin 2`, with A indexed by
`0` and B by `1`, let `x` and `y` be the corresponding mole fractions of A, with `0 < x, y < 1`.
The following algebraic identities hold for any such pair of compositions. In the physical
application, they describe one liquid and equilibrium vapor state at fixed pressure.

The relative volatility of A with respect to B is `α = (y / x) / ((1 - y) / (1 - x))`, the ratio
of their vapor–liquid distribution coefficients. Writing `O(s) = s / (1 - s)`, it satisfies
`O(y) = α O(x)`, equivalently `y = α x / (1 + (α - 1) x)`. If `α > 1`, then `y > x`; if `α = 1`,
then `y = x`. No thermodynamic equilibrium law is assumed in these algebraic identities.
Constancy of `α` over a range of equilibrium compositions is an additional model assumption.

Sources: Phillip C. Wankat, *Separation Process Engineering*, 5th ed., §7.1, Eq. (7-1), applying
the defining ratio (2-6a), https://www.informit.com/articles/article.aspx?p=3167983&seqNum=2;
4th ed., §9.3, "Simple Binary Batch Distillation", binary equilibrium curve (2-22b),
https://www.informit.com/articles/article.aspx?p=2738308&seqNum=4. -/
public theorem_wanted relative_volatility (liquid vapor : Fin 2 → ℝ)
    (h_liquid : ∀ i, 0 ≤ liquid i) (h_vapor : ∀ i, 0 ≤ vapor i)
    {x y : ℝ} (hx : x = moleFraction liquid 0) (hy : y = moleFraction vapor 0)
    (hx_pos : 0 < x) (hx_lt_one : x < 1) (hy_pos : 0 < y) (hy_lt_one : y < 1) :
    let α := (y / x) / ((1 - y) / (1 - x))
    let O : ℝ → ℝ := fun s => s / (1 - s)
    α = (moleFraction vapor 0 / moleFraction liquid 0) /
      (moleFraction vapor 1 / moleFraction liquid 1) ∧
    O y = α * O x ∧
    y = α * x / (1 + (α - 1) * x) ∧
    (1 < α → x < y) ∧
    (α = 1 → y = x)

end WantedExt.Chemistry
