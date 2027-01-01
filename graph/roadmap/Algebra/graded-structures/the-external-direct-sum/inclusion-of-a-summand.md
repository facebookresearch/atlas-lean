# Inclusion of a summand in an external direct sum

Let $I$ be an index set with decidable equality and let $M_i$ be an additive commutative monoid for each $i\in I$.
For each $i\in I$, the summand inclusion is the additive homomorphism

$$
\iota_i\colon M_i\longrightarrow\bigoplus_{j\in I} M_j
$$

that sends $x\in M_i$ to the family with entry $x$ at $i$ and zero at every other index.
For $I=\varnothing$ there are no summand inclusions.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`DirectSum.of`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/DirectSum/Basic.lean#L129-L130 "DirectSum.of").
