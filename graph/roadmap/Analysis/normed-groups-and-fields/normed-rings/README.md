# Normed rings

A normed ring consists of a ring, a real-valued norm and a metric. They satisfy $d(x,y)=‖-x+y‖$ and $‖xy‖≤‖x‖‖y‖$. Multiplication need not be commutative. Here $x,y$ are ring elements, $d$ is the metric and $\|\cdot\|$ the norm.

## Idea

The metric makes norm zero detect equality; the product estimate ensures that multiplying elements does not increase size faster than their two norms allow.

## Statements

- [A submultiplicative norm inducing the metric](a-submultiplicative-norm-inducing-the-metric.md) (`NormedRing`)

## In Mathlib

- [The norm of a finite-order element under multiplicative norm hypotheses](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Ring/Finite.lean#L29 "IsOfFinOrder.norm_eq_one") (`Analysis/Normed/Ring/Finite`)
- [Products of a term tending to zero and a bounded term](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Ring/Lemmas.lean#L35 "Filter.Tendsto.zero_mul_isBoundedUnder_le") (`Analysis/Normed/Ring/Lemmas`)
- [Transporting the normed ring structure along an equivalence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Ring/TransferInstance.lean#L36 "Equiv.normedRing") (`Analysis/Normed/Ring/TransferInstance`)
