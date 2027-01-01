# Divisibility in a product of semigroups

Let $I$ be a set and let $S_i$ be a semigroup for each $i\in I$. Give $S=\prod_{i\in I}S_i$ coordinatewise multiplication. In any of these semigroups, $a\mid b$ means that $b=ac$ for some element $c$ of the same semigroup. For $x,y\in S$,

$$
x\mid y\quad\Longleftrightarrow\quad \forall i\in I,\quad x_i\mid y_i.
$$

Neither commutativity nor an identity is required. For $I=\varnothing$ the product has one element and both conditions hold.

## Sources

- Mathlib, [`pi_dvd_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Divisibility/Prod.lean#L42-L43) in `Mathlib.Algebra.Divisibility.Prod`.
