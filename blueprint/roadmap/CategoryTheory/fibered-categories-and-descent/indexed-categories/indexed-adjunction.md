# Indexed adjunction

Let $\mathcal C,\mathcal D$ be $\mathcal S$-indexed categories, and let
$L:\mathcal C\to\mathcal D$ and $R:\mathcal D\to\mathcal C$ be indexed functors.
An **$\mathcal S$-indexed adjunction** $L\dashv R$ is an adjunction between their
Grothendieck constructions whose unit $\eta:1\to RL$ and counit $\epsilon:LR\to1$
are vertical: their component at an object over $A$ lies over $1_A$ in $\mathcal S$.
They satisfy the usual two triangle identities.

Equivalently this is an adjunction in the 2-category of fibrations over $\mathcal S$,
with base-preserving cartesian functors and vertical natural transformations as its
1- and 2-cells. It supplies ordinary fibre adjunctions $L_A\dashv R_A$, with units and
counits compatible with reindexing. An ordinary adjunction of underlying categories with
no verticality/reindexing compatibility is not an indexed adjunction.

## Depends on

- [Indexed functor](indexed-functor.md)
- [Grothendieck construction](grothendieck-construction.md)
- [Adjunction](../../adjunctions-and-kan-extensions/adjunction.md)
- [Natural transformation](../../categories-and-functors/natural-transformation.md)

## Proof depends on

## Sources

- B. Jacobs, *Categorical Logic and Type Theory*, North-Holland, 1999,
  Definition 1.8.6(i), pp. 83–84, and Lemma 1.8.9 for the fibrewise Beck–Chevalley
  description. [Book](https://www.cs.ru.nl/B.Jacobs/CLT/bookinfo.html).
