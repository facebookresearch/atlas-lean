# Plane automorphisms that fix a line of the tree have finite order

Let $K$ be a field of characteristic zero, and let $G(K)$ be the group of the polynomial automorphisms of the plane over $K$, with its action on the tree of the [Jung–van der Kulk theorem](../jung-van-der-kulk-theorem.md). Suppose that $h\in G(K)$ fixes every vertex of a bi-infinite line in this tree, that is, of the image of an injective path indexed by the integers.

Then $h$ has finite order, and it is conjugate in $G(K)$ to a map

$$
(x,y)\longmapsto(\alpha x,\beta y)
$$

with roots of unity $\alpha,\beta\in K$. In particular, if $1$ and $-1$ are the only roots of unity in $K$, as for $K=\mathbb R$, then $h^2=\mathrm{id}$.

## Depends on

- [Jung–van der Kulk theorem](../jung-van-der-kulk-theorem.md), for the group and its tree
- [Order of an element of a group](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)

## Proof depends on

- [Jung–van der Kulk theorem](../jung-van-der-kulk-theorem.md)
- [Bass–Serre tree characterization of amalgamated free products](../../../../Geometry/geometric-group-theory/bass-serre-theory/amalgam-tree-characterization.md), for the stabilizers of the vertices and the edges

## Expansion

The proof follows the line through its edges. At an affine step the linear part of $h$ has two invariant lines, and the two multipliers $\alpha,\beta$ change places. At an elementary step with a polynomial of degree $d\ge2$ they satisfy $\alpha=\beta^d$. So they are roots of unity, and a power of $h$ is a translation, which has to be trivial. An expansion compares this with the diagonal multipliers in equation (34) of the cited article.

## Sources

- A. Gómez and J. D. Meiss, [*Reversors and symmetries for polynomial automorphisms of the complex plane*](https://doi.org/10.1088/0951-7715/17/3/012), *Nonlinearity* **17** (2004), 975–1000. Locators refer to the [author-hosted copy of the published article](https://amath.colorado.edu/faculty/jdm/papers/Reversors.pdf): §4.2, Theorem 11 and its proof, p. 986, for the multipliers of the square of a reversor, as background.

The statement in this form and its proof are derived here.
