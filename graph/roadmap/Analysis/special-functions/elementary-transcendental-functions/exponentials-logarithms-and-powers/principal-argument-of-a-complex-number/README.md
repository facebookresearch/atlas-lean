# Principal argument of a complex number

For nonzero $z\in\mathbb C$, the principal argument is the unique $\theta\in(-\pi,\pi]$ for which $z=|z|e^{i\theta}$. At zero the argument is defined to be zero.

## Idea

Walking around the unit circle from $1$, the phase increases to $\pi$ at $-1$. Immediately past that point its representative jumps back near $-\pi$, even though the point moves continuously.

## Statements

- [A phase chosen in one turn](a-phase-chosen-in-one-turn.md) (`Complex.arg`)

## In Mathlib

- [Measuring the unoriented angle of two nonzero vectors by the argument of their quotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Angle.lean#L41 "Complex.angle_eq_abs_arg") (`Mathlib/Analysis/Complex/Angle`, `Complex.angle_eq_abs_arg`)
- [Testing whether two complex vectors lie on the same ray by comparing arguments](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Arg.lean#L35 "Complex.sameRay_iff") (`Mathlib/Analysis/Complex/Arg`, `Complex.sameRay_iff`)
