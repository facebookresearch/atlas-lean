# Roots of the Robin equations for the first eigenvalue of a ball

1. For every real $c<1$ the equation $z\cot z=c$ has exactly one solution $z\in(0,\pi)$.
2. For every real $c>1$ the equation $z\coth z=c$ has exactly one solution $z>0$.

More precisely, $z\mapsto z\cot z$ decreases strictly from $1$ to $-\infty$ on $(0,\pi)$, with limit $1$ at $0$, and $z\mapsto z\coth z$ increases strictly from $1$ to $\infty$ on $(0,\infty)$, with limit $1$ at $0$.

## Depends on

None.

## Proof depends on

- [Intermediate value theorem](../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- The derivatives of $\sin$ and $\sinh$ (Mathlib, `Real.hasDerivAt_sin` and `Real.hasDerivAt_sinh`), for the limits at $0$
- $\sin x<x$ and $x<\sinh x$ for $x>0$ (Mathlib, `Real.sin_lt` and `Real.self_lt_sinh_iff`), for the monotonicity

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
