# Preservation of indexed products

Let $\mathcal S$ have pullbacks. Let $\mathcal C,\mathcal D$ be $\mathcal S$-indexed
categories with indexed products, and $T:\mathcal C\to\mathcal D$ an indexed functor.
It **preserves $\mathcal S$-indexed products** if for every $f:A\to B$ the canonical
comparison

$$
T_B\Pi^{\mathcal C}_f\longrightarrow\Pi^{\mathcal D}_f T_A
$$

is an isomorphism. The comparison is the right-adjoint transpose, under
$f^*_{\mathcal D}\dashv\Pi^{\mathcal D}_f$, of

$$
f^*_{\mathcal D}T_B\Pi^{\mathcal C}_fX
\cong T_A f^*_{\mathcal C}\Pi^{\mathcal C}_fX\longrightarrow T_A X,
$$

using the indexed functor's reindexing isomorphism and the counit in $\mathcal C$.
Invertibility of this canonical comparison, not merely existence of some isomorphism,
is the preservation property.

## Depends on

- [Indexed functor](indexed-functor.md)
- [Indexed products](indexed-products.md)
- [Adjunction](../../adjunctions-and-kan-extensions/adjunction.md)

## Proof depends on

## Sources

- B. Jacobs, *Categorical Logic and Type Theory*, North-Holland, 1999,
  Definition 1.9.4 and the canonical-mate formulation of preservation in §1.8,
  especially 1.8.11. [Book](https://www.cs.ru.nl/B.Jacobs/CLT/bookinfo.html).
