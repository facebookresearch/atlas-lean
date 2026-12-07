# Preservation of indexed coproducts

Let $\mathcal S$ have pullbacks. Let $\mathcal C,\mathcal D$ be $\mathcal S$-indexed
categories with indexed coproducts, and $T:\mathcal C\to\mathcal D$ an indexed functor.
It **preserves $\mathcal S$-indexed coproducts** if for every $f:A\to B$ the canonical
comparison

$$
\Sigma^{\mathcal D}_f T_A\longrightarrow T_B\Sigma^{\mathcal C}_f
$$

is an isomorphism. This comparison is the left-adjoint transpose, under
$\Sigma^{\mathcal D}_f\dashv f^*_{\mathcal D}$, of

$$
T_A X\longrightarrow T_A f^*_{\mathcal C}\Sigma^{\mathcal C}_fX
\cong f^*_{\mathcal D}T_B\Sigma^{\mathcal C}_fX,
$$

using the unit in $\mathcal C$ and the indexed functor's reindexing isomorphism. Its
canonical nature is part of the definition; an unrelated isomorphism between the functors
is insufficient.

## Depends on

- [Indexed functor](indexed-functor.md)
- [Indexed coproducts](indexed-coproducts.md)
- [Adjunction](../../adjunctions-and-kan-extensions/adjunction.md)

## Proof depends on

## Sources

- B. Jacobs, *Categorical Logic and Type Theory*, North-Holland, 1999,
  Definitions 1.9.4 and the canonical-mate formulation of preservation in §1.8,
  especially 1.8.11. [Book](https://www.cs.ru.nl/B.Jacobs/CLT/bookinfo.html).
- P. T. Johnstone, *Remarks on punctual local connectedness*, TAC 25 (2011), 51–63,
  Proposition 3.2 and Corollary 3.3's proof for this indexed-preservation terminology.
  [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
