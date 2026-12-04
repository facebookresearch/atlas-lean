# Cartesian left additive categories

A category $\mathcal X$ is **left additive** if each hom-set $\mathcal X(A,B)$ is a commutative
monoid, with sum $f+g$ and zero $0$, such that precomposition is additive:

$$
(g+h)\circ f=g\circ f+h\circ f,\qquad 0\circ f=0
$$

for all $f:A'\to A$ and $g,h:A\to B$. A morphism $h$ is **additive** if postcomposition with it is
additive as well, $h\circ(f+g)=h\circ f+h\circ g$ and $h\circ0=0$. Additive morphisms are
generally the exception: in the category of commutative monoids and arbitrary functions between
them, with pointwise sums, the additive morphisms are the monoid homomorphisms.

A **cartesian left additive category** is a left additive category with finite products in which
the projections $\pi_0,\pi_1$ and the diagonals are additive and $f\times g$ is additive whenever
$f$ and $g$ are; equivalently, the projections are additive and the pairing $\langle f,g\rangle$ of
additive morphisms is additive. Equivalently again, it is a category with finite products in which
every object carries a chosen commutative monoid structure $(+_A:A\times A\to A,\;0_A:1\to A)$
compatible with products,
$+_{A\times B}=\langle +_A\circ(\pi_0\times\pi_0),\;+_B\circ(\pi_1\times\pi_1)\rangle$ and
$0_{A\times B}=\langle0_A,0_B\rangle$, the sum of morphisms $f,g:X\to B$ being
$f+g=+_B\circ\langle f,g\rangle$. The additive morphisms then form a subcategory with
biproducts.

## Depends on

- [Category](../../../categories-and-functors/category.md)
- [Terminal object](../../../limits-and-colimits/shapes-of-limits/terminal-object.md)
- [Limit of a diagram](../../../limits-and-colimits/limits-of-diagrams/limit-of-diagram.md)

## Proof depends on

## Sources

- R. F. Blute, J. R. B. Cockett and R. A. G. Seely, *Cartesian differential categories*, Theory and
  Applications of Categories 22 (2009), no. 23, 622–672: Definition 1.1.1 (left additive
  categories and additive maps), Example 1.1.4, Definition 1.2.1, Proposition 1.2.2 (the
  equivalent forms) and Corollary 1.2.4.
  [TAC](http://www.tac.mta.ca/tac/volumes/22/23/22-23abs.html).
