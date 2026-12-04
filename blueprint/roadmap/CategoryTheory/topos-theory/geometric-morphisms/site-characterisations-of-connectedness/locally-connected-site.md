# Locally connected sites

Let $(\mathcal C,J)$ be a small site. For a sieve $R$ on $U\in\mathcal C$, regard $R$ as
the full subcategory of $\mathcal C/U$ whose objects are its arrows $r:V\to U$; a morphism
$r\to r'$ is a map $h:V\to V'$ with $r'h=r$.

The site is **locally connected** if this category is connected for every $J$-covering
sieve: it is nonempty and any two of its objects are joined by a finite zigzag of
morphisms. Following Johnstone, it is **connected and locally connected** if, in addition,
$\mathcal C$ has a terminal object.

This is a property of the covering sieves as categories, not merely of the collection of
objects of $\mathcal C$. No subcanonicity, finite products, or pullbacks in $\mathcal C$
are required to state it. The empty category may satisfy the locally connected condition
vacuously, but it has no terminal object.

## Depends on

- [Grothendieck topologies](../../../sites-and-sheaves/grothendieck-topology.md)
- [Connected category](../../../examples-of-categories/connected-category.md)

## Proof depends on

## Sources

- P. T. Johnstone, *Remarks on punctual local connectedness*, Theory and Applications of
  Categories 25 (2011), 51–63, §1, paragraph preceding Proposition 1.2.
  [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
