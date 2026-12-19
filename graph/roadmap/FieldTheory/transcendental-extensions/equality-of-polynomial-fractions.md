# Equality of polynomial fractions by cross multiplication

Let $R$ be a commutative integral domain and let $P,Q,U,V\in R[X]$ with $Q\ne 0$ and $V\ne 0$. In the fraction field of $R[X]$,

$$
\frac{P}{Q}=\frac{U}{V}\quad\Longleftrightarrow\quad PV=UQ.
$$

The equality on the right is in $R[X]$. Neither fraction has to be in lowest terms, and either numerator may vanish.

## Sources

- Mathlib, [the cross-product equivalence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/Defs.lean#L170-L174 "RatFunc.mk_eq_mk"), with [the fraction constructor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/Defs.lean#L131-L139 "RatFunc.mk").
