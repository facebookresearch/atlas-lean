/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# On generalized Leonardo `p`-numbers

Statements from Kantaphon Kuhapatanakul and Pongpol Ruankong
as presented in "On Generalized Leonardo `p`-Numbers",
*Journal of Integer Sequences* 27 (2024), Article 24.4.6
(<https://cs.uwaterloo.ca/journals/JIS/VOL27/Kuhapatanakul/kuha13.pdf>).

The Fibonacci `p`-numbers `F_p` (`F_p(0) = 0`,
`F_p(1) = ⋯ = F_p(p) = 1`, `F_p(n) = F_p(n-1) +
F_p(n-p-1)`), the generalized Leonardo `p`-numbers
`ℒ_{p,k}` (`1` on `[0, p]`,
`ℒ(n) = ℒ(n-1) + ℒ(n-p-1) + k`), and the two-sided
auxiliary sequences `A_p`, `B_p` (elements of the paper's
`H(p)`: `H(n) = H(n-1) + H(n-p) - H(n-2p-1)` on `ℤ`, with
the initial values on `[-p, p]` given in the paper) are
`leonardoPK`, `seqAZ`, `seqBZ` (the Fibonacci `p`-numbers are the existing
`MetaMathlibExt.fibonacciP`, cast to `ℤ`). The companion
matrix `Q_p` (for `p ≥ 2`) is `companionQ`, from the
paper's displayed examples; Theorem 9's entry formula for
`Q_p^n` is `qPowEntry` (the paper's display of the `B`
rows has the index direction after the first entry
reversed relative to the actual powers, and its display
of rows `p` to `2p` omits the minus sign on the `A`
terms: it prints the bottom-right entry as `A_p(n-2p)`,
which is `A_2(-4) = -1` at `p = 2`, `n = 0`, where the
identity matrix has `1`; the formula in
`MathlibExt.NumberTheory.LeonardoPCompanionQPowApply`
is the one matching `Q_p^n`, verified entrywise there). `R_{p,m}`
for `ℋ ∈ H(p)` is `rMatrix`. Proposition 7 and the matrix
results are stated for `p ≥ 2`, the range of the paper's
main-results section (Proposition 7(i) fails at `p = 1`).
Theorem 13 (`leonardoPK_honsberger`) is proved in
`MathlibExt.NumberTheory.LeonardoPLeonardoPKHonsberger`; its
summation index `j` in `ℒ_{p,k}(m-j)` is the printed typo for `i`.
-/
module

public import MathlibExt.NumberTheory.LeonardoPAuxiliaryRelation

public import MathlibExt.NumberTheory.LeonardoPAuxiliaryConvolution

public import MathlibExt.NumberTheory.LeonardoPAuxiliarySums

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.LeonardoP
public import MathlibExt.NumberTheory.LeonardoPFibonacciSum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.NumberTheory.LeonardoPCompanionQPowApply
public import MathlibExt.NumberTheory.LeonardoPLeonardoPKHonsberger
public import MathlibExt.NumberTheory.LeonardoPStrideSum

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.LeonardoPWanted




end MathlibExt.NumberTheory.LeonardoPWanted
