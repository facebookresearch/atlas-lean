# Maximal ideals of a quotient ring

For a commutative ring $R$ and an ideal $I$, inverse image under $R\to R/I$ is a bijection between maximal ideals of $R/I$ and maximal ideals of $R$ containing $I$.

## Proof sketch

The surjective ideal order correspondence identifies ideals of $R/I$ with the interval of ideals containing the projection kernel $I$. An ideal in this interval is maximal proper in the interval exactly when it is maximal proper among all ideals: every larger ideal still contains $I$. Thus the order isomorphism restricts to the claimed bijection. If $I=R$, both sets are empty.

## Depends on

- [Ideal of a ring](../ideal.md)
- [Quotient ring of a commutative ring by an ideal](../quotient-ring.md)

## Proof depends on

- [Ideal correspondence for a surjective ring map](surjective-ring-map-ideal-correspondence.md)

## Sources

- Mathlib 4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Maps.lean#L613), Ideal.relIsoOfSurjective, with Ideal.mk_ker in Ideal.Quotient.Operations; the maximal-ideal restriction is the stated elementary order argument.
