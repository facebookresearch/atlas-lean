# Derivative of the absolute value

For every real $x$, Mathlib’s total derivative of $t↦|t|$ at $x$ is the real value of the sign of $x$: $-1$ for $x<0$, $1$ for $x>0$ and $0$ for $x=0$. The zero case uses the default for a nonexistent derivative and does not assert differentiability there.

## Idea

On either side of zero the function is a straight line. At zero the two one-sided slopes disagree.

## Statements

- [The total derivative agrees with the sign function](the-total-derivative-agrees-with-the-sign-functi.md) (`deriv_abs`)
