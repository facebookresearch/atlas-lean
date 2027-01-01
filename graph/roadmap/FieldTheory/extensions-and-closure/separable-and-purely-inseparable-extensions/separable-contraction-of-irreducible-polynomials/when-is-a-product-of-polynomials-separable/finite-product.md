# A finite product of pairwise coprime separable polynomials is separable

Let $R$ be a commutative ring with identity. Let $(f_i)_{i\in I}$ be a family in $R[X]$ and let $S\subseteq I$ be finite. Say that $h\in R[X]$ is separable when $ah+bh'=1$ for some $a,b\in R[X]$, with $h'$ the formal derivative. Assume that:

- $f_i$ is separable for every $i\in S$;
- for every pair of distinct indices $i,j\in S$ there are $u,v\in R[X]$ with $u f_i+v f_j=1$.

Then $\prod_{i\in S} f_i$ is separable. The assumptions concern only indices in $S$; when $S$ is empty the product is $1$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.separable_prod'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Separable.lean#L192 "Polynomial.separable_prod'").
