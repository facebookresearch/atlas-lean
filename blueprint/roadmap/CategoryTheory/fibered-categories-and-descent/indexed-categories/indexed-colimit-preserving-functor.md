# Preservation of indexed colimits

Let $\mathcal S$ have pullbacks. Let $\mathcal C,\mathcal D$ be $\mathcal S$-indexed
categories with finite colimits in every fibre, preserved by reindexing, and with indexed
coproducts. An indexed functor $T:\mathcal C\to\mathcal D$ **preserves $\mathcal S$-indexed
colimits** if:

1. every fibre functor $T_A:\mathcal C_A\to\mathcal D_A$ preserves finite colimits; and
2. $T$ preserves indexed coproducts, that is, every canonical comparison
   $\Sigma^{\mathcal D}_fT_A\to T_B\Sigma^{\mathcal C}_f$ is invertible for $f:A\to B$.

The finite-colimit clause includes initial objects, binary coproducts and coequalizers in
each fibre. The indexed clause uses dependent sums over base objects, not only colimits
indexed by external sets in the underlying category. These are the two clauses of indexed
colimit preservation in the terminology used for direct images of geometric morphisms.

## Depends on

- [Indexed functor](indexed-functor.md)
- [Indexed coproducts](indexed-coproducts.md)
- [Preservation of indexed coproducts](indexed-coproduct-preserving-functor.md)

## Proof depends on

## Sources

- P. T. Johnstone, *Remarks on punctual local connectedness*, TAC 25 (2011), 51–63,
  proof of Corollary 3.3 (p. 61), explicitly giving the two defining clauses.
  [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
- B. Jacobs, *Categorical Logic and Type Theory*, North-Holland, 1999,
  §§1.8–1.9 for fibrewise structure and dependent coproducts; §7.4 for the associated
  internal-diagram formulation, dualizing the limit construction.
  [Book](https://www.cs.ru.nl/B.Jacobs/CLT/bookinfo.html).
