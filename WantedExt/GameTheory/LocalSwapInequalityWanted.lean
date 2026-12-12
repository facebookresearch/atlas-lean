/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.FairDivision.Indivisible
public import MathlibExt.GameTheory.FairDivision.MaxNashWelfare

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.Indivisible

/-- **Local swap inequality at a maximum Nash welfare allocation.** For finite agents and
indivisible goods with additive nonnegative valuations, suppose `A` maximizes Nash welfare
and every agent has positive bundle value. Transferring any good `g` from agent `j` to a
distinct agent `i` cannot increase the product of their values. The expanded inequality
also holds, and the ratio bound holds when both `v j g` and the value remaining for `j`
are positive. When the remaining value is zero, the product inequality still holds;
no ratio bound is asserted.

With every agent positive, the refined `IsMaxNashWelfare` rule agrees with maximizing
`nashWelfare`, the full product of bundle values.

Source: I. Caragiannis, D. Kurokawa, H. Moulin, A. D. Procaccia, N. Shah and J. Wang,
*The Unreasonable Fairness of Maximum Nash Welfare*, ACM Transactions on Economics
and Computation 7(3) (2019); EC 2016. -/
theorem_wanted localSwap_inequality_of_isMaxNashWelfare
    {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    (v : ι → γ → ℝ) (A : γ → ι)
    (hv : ∀ i g, 0 ≤ v i g) (hA : IsMaxNashWelfare v A)
    (hpos : ∀ i, 0 < value v A i)
    (i j : ι) (hij : i ≠ j) (g : γ) (hg : g ∈ bundle A j) :
    (value v A i + v i g) * (value v A j - v j g) ≤ value v A i * value v A j ∧
      v i g * (value v A j - v j g) ≤ value v A i * v j g ∧
      (0 < v j g → 0 < value v A j - v j g →
        v i g / v j g ≤ value v A i / (value v A j - v j g))

end MathlibExt.GameTheory.FairDivision.Indivisible
