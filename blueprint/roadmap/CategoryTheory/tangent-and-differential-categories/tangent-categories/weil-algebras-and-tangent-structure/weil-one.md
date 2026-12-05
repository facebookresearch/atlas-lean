# The subcategory Weil₁

Let $k$ be a field, the rig $\mathbb N$, the ring $\mathbb Z$, or the rig $2=\{0,1\}$ with the
usual multiplication and $1+1=1$. Let $W=k[x]/(x^2)$ and, for $n\in\mathbb N$,
$W^n=k[x_1,\ldots,x_n]/(x_ix_j:1\le i\le j\le n)$, the $n$-th power of $W$, with $W^0=k$. These
are augmented commutative $k$-algebras, the augmentation sending every generator to $0$.

**$k$-Weil₁** is the category whose objects are the closure of $\{W^n:n\in\mathbb N\}$ under finite
tensor products, that is, the algebras $W^{n_1}\otimes\cdots\otimes W^{n_m}$, and whose morphisms
are all algebra homomorphisms compatible with units and augmentations. When $k$ is a field its
objects are Weil algebras over $k$, finite-dimensional augmented $k$-algebras whose augmentation
ideal consists of nilpotent elements, so it is a full subcategory of the category Weil of Weil
algebras and augmentation-preserving algebra homomorphisms described on
[finite products and coproducts of Weil algebras](weil-finite-products-and-coproducts.md).

Every object has a presentation $k[x_1,\ldots,x_n]/\{x_ix_j:x_i\sim x_j\}$ for a symmetric,
reflexive relation $\sim$ on the generators, and is a finitely generated free $k$-module.
Regarding $\sim$ without its loops as a graph on the generators, the objects of Weil₁ are exactly
the algebras whose graph is *piecewise complete*, a disjoint union of complete graphs: tensor
products correspond to disjoint unions and the powers $W^n$ to complete graphs. For instance the
power $W^2$ and the copower $2W=W\otimes W$ belong to Weil₁, while $W\times2W$ does not.

Weil₁ is monoidal under the tensor product, the coproduct of augmented algebras, with unit $k$.
For $k=\mathbb N$ it is, up to equivalence, Garner's category of the formal tensor products
$W^{n_1}\otimes\cdots\otimes W^{n_m}$ and the rig homomorphisms between the corresponding
commutative rigs. Its image in commutative rigs is closed under the tangent structure
$A\mapsto A[x]/(x^2)$ of commutative rigs, for which $T_n(A)\cong W^n\otimes A$, so it is a
tangent category with $T(A)=W\otimes A$; this is the tangent category of
[Leung's classification](leung-classification.md).

## Depends on

- [Category](../../../categories-and-functors/category.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Finitely generated module](../../../../RingTheory/modules/finitely-generated-module.md)
- [Finite products and coproducts of Weil algebras](weil-finite-products-and-coproducts.md)
- [Tangent structures and tangent categories](../tangent-structures/tangent-structure.md)

## Proof depends on

## Sources

- P. Leung, *Classifying tangent structures using Weil algebras*, Theory and Applications of
  Categories 32 (2017), no. 9, 286–337: Definitions 3.1 and 3.3 (Weil algebras and the category
  Weil), Definition 4.2 and Remarks 4.3–4.4 (Weil₁ over $k$),
  the end of §3 (presentations over $\mathbb N$, $\mathbb Z$ and $2$, free underlying modules),
  §4 after Remark 4.4 and §6, Definitions 6.1–6.3, Proposition 6.6, Definition 6.7 and Remark 6.5
  (graphs of objects, piecewise complete graphs), Definition 7.1 (the rig $2$), and Theorem 14.1
  (the monoidal structure).
  [TAC](http://www.tac.mta.ca/tac/volumes/32/9/32-09abs.html).
- R. Garner, *An embedding theorem for tangent categories*, Advances in Mathematics 323 (2018),
  668–687, doi:10.1016/j.aim.2017.10.039, Examples 2(iv)–(vi): the tangent structure on
  commutative rigs and its restriction to the category of the algebras
  $W_{n_1}\otimes\cdots\otimes W_{n_k}$ over $\mathbb N$.
  [arXiv:1704.08386v3, the final journal version](https://arxiv.org/abs/1704.08386v3).
