# Ritt neighbors connect complete polynomial decompositions

Let $K$ be an algebraically closed field and let $f\in K[X]$ have degree $N>1$. Assume that $K$ has characteristic zero, or has positive characteristic $p$ with $p\nmid N$. Any two complete decompositions of $f$ over $K$ can be joined by a finite sequence of complete decompositions of $f$ in which every two consecutive lists are Ritt neighbors. An allowed step may be an intermediate affine change; it need not be a nontrivial Ritt move.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closure-existence.md)
- [Complete functional decomposition over a coefficient field](complete.md)
- [Ritt neighbors and nontrivial Ritt moves](neighbors.md)
- [Equivalence of decompositions by intermediate affine changes](affine-equivalence.md)

## Proof depends on

- [Complete functional decomposition over a coefficient field](complete.md)
- [Ritt neighbors and nontrivial Ritt moves](neighbors.md)
- [Finite subgroups of a cyclic group are determined by their orders](../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroups-of-cyclic-group-determined-by-order.md)
- [Subfield](../../../rings-and-fields/subfield.md)
- [Every polynomial over a field has a splitting field](../../../../FieldTheory/extensions-and-closure/splitting-field-existence.md)

## Expansion

The proof still needs the correspondence between decomposition classes and intermediate-field chains, the reduction to a cyclic subgroup, and the maximal-chain replacement lemma (§2.1–2.2, Corollary 2.3 and Lemmas 2.5 and 2.10).

## Related results

- [Lüroth's theorem](https://github.com/facebookresearch/atlas-lean/blob/090b4e71bbd43ced45bd1f3905af022527640905/graph/roadmap/FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/luroth-theorem.md)
- [The order-reversing Galois correspondence](https://github.com/facebookresearch/atlas-lean/blob/4e8d884b29d6df2ee5a1aa4102bc4f6e56eb01b2/graph/roadmap/FieldTheory/galois-theory/galois-correspondence-and-fixed-fields/finite-galois-correspondence.md)

## Sources

- Michael E. Zieve and Peter Müller, [*On Ritt’s polynomial decomposition theorems*](https://arxiv.org/pdf/0807.3578v1), arXiv:0807.3578v1, Theorem 2.1, p. 6, proof, pp. 8–9, and §2.3, p. 12, distinguishing moves from affine changes. For the stated algebraically closed fields beyond the complex case, see §5.2, p. 31.
