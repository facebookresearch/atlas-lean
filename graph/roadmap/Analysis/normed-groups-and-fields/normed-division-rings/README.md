# Normed division rings

A normed division ring is a division ring equipped with a real-valued norm and a metric satisfying $d(x,y)=‖-x+y‖$ and $‖xy‖=‖x‖‖y‖$. Here $x,y$ range over the ring, $d$ denotes the metric, and $\|\cdot\|$ the norm. Multiplication need not commute; inversion uses $0^{-1}=0$.

## Idea

The multiplicative equality is stronger than the usual ring norm estimate. On a nonzero element it also determines the norm of the inverse.

## Statements

- [A multiplicative norm inducing the metric](a-multiplicative-norm-inducing-the-metric.md) (`NormedDivisionRing`)

## In Mathlib

- [The completeness construction available for normed fields](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Field/Instances.lean#L24 "NormedField.instCompletableTopField") (`Analysis/Normed/Field/Instances`)
- [Nonzero left multiplication as a dilation equivalence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Field/Lemmas.lean#L42 "DilationEquiv.mulLeft") (`Analysis/Normed/Field/Lemmas`)
- [From weak local compactness to properness for nontrivially normed fields](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Field/ProperSpace.lean#L39 "ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace") (`Analysis/Normed/Field/ProperSpace`)
- [Transporting a normed field structure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Field/TransferInstance.lean#L31 "Equiv.normedField") (`Analysis/Normed/Field/TransferInstance`)
