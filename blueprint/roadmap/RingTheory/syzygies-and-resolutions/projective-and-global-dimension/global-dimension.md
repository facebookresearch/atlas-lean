# Global dimension of a ring

A commutative ring $R$ has *finite global dimension* if there is an integer $n$ such that every $R$-module
has a projective resolution of length at most $n$; the least such $n$ is the *global dimension*
of $R$. Otherwise the global dimension is $\infty$.

## Expansion

Statement prerequisites:

- [Projective dimension of an object](projective-dimension.md)

## Remarks

- For $R$ nonzero, the global dimension is equivalently the supremum of the
  [projective dimensions](projective-dimension.md) of all $R$-modules, and it suffices to take the supremum over
  the cyclic modules $R/I$ (Stacks Lemma 10.109.12).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.109 (Rings of finite global dimension), Definition 10.109.10
  and Lemma 10.109.12, <https://stacks.math.columbia.edu/tag/00O2>.
