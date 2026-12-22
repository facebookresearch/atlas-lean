# Removing the singularity at a periodic cusp

Let $h>0$ and let $f:\mathbb C\to\mathbb C$ have real period $h$. Suppose $f$ is complex differentiable and bounded for all sufficiently large imaginary parts. In the coordinate $q=\exp(2\pi i z/h)$ write $F(q)=f(z)$ for $q\ne0$ and extend $F$ at zero by its punctured limit. Then $F$ is complex differentiable at zero.

## Idea

The exponential coordinate identifies translates by $h$ and sends increasing height toward the centre of a punctured disc. Boundedness near that missing point rules out a pole or an essential singularity.

## Statements

- [Differentiability at the missing exponential coordinate](differentiability-at-the-missing-exponential-coo.md) (`Function.Periodic.differentiableAt_cuspFunction_zero`)

## In Mathlib

- [Positive integral periods send the upper half-plane inside the unit disc](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/UpperHalfPlane/Exp.lean#L40 "UpperHalfPlane.norm_qParam_lt_one") (`Mathlib/Analysis/Complex/UpperHalfPlane/Exp`, `UpperHalfPlane.norm_qParam_lt_one`)
- [Expressing boundedness as the imaginary part tends to infinity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/UpperHalfPlane/FunctionsBoundedAtInfty.lean#L47 "UpperHalfPlane.IsBoundedAtImInfty") (`Mathlib/Analysis/Complex/UpperHalfPlane/FunctionsBoundedAtInfty`, `UpperHalfPlane.IsBoundedAtImInfty`)
