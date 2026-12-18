/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Order.CompletePartialOrder

/-!
# Run-times

A run-time maps each program state, which assigns a value to each variable as in
`Cslib.IMP.ProbabilisticProgram`, to an extended nonnegative real. `RunTime` is reducible, so the
pointwise order, the ω-complete partial order, its bottom element and the pointwise operations are
Mathlib's instances on function types.

## References

* [B. L. Kaminski, J.-P. Katoen, C. Matheja and F. Olmedo, *Weakest precondition reasoning for
  expected run-times of probabilistic programs*][kaminski2016weakest]
-/

@[expose] public section

namespace Cslib.IMP.ProbabilisticProgram

/-- **Run-times.** A run-time is a function $f : \Sigma \to [0, \infty]$ from program states, which
assign a value to each variable, to the nonnegative reals extended with $\infty$. Run-times are
ordered pointwise: $f \preceq g$ when $f(\sigma) \le g(\sigma)$ for every state $\sigma$. With this
order they form an $\omega$-complete partial order. Its least element is
$\mathbf{0} = \lambda\sigma.\, 0$, the run-time that is zero everywhere, and every $\omega$-chain
$f_1 \preceq f_2 \preceq \cdots$ has the pointwise supremum
$\sup_n f_n = \lambda\sigma.\, \sup_n f_n(\sigma)$. Constants, sums, scalar multiples, pointwise
maxima and products with $[0, 1]$-valued functions of states are taken pointwise as well.

Source: [B. L. Kaminski, J.-P. Katoen, C. Matheja and F. Olmedo, *Weakest precondition reasoning
for expected run-times of probabilistic programs* (§3, author copy pp. 6, 8 and
9)][kaminski2016weakest]. -/
abbrev RunTime (Var Val : Type*) : Type _ :=
  (Var → Val) → ENNReal

end Cslib.IMP.ProbabilisticProgram
