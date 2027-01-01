# Evaluation of an induced additive map on a summand

Let $I$ be an index set with decidable equality. Let $N$ and the $M_i$ for $i\in I$ be additive commutative monoids.
Given additive homomorphisms $f_i\colon M_i\to N$, let $F\colon\bigoplus_{j\in I}M_j\to N$ be the induced additive homomorphism
that sends a finitely supported family $(x_j)$ to the sum of $f_j(x_j)$ over its support, with empty sum zero.
Write $\iota_i$ for the inclusion of the $i$-th summand. For every $i\in I$ and $x\in M_i$,

$$
F(\iota_i(x))=f_i(x).
$$

For $I=\varnothing$ there is no index to test.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`DirectSum.toAddMonoid_of`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/DirectSum/Basic.lean#L225-L226 "DirectSum.toAddMonoid_of").
