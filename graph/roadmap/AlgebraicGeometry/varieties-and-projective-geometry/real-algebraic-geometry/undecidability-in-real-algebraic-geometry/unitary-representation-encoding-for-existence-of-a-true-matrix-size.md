# Unitary representation encoding for existence of a true matrix size

There is a computable map taking a finite presentation $P$ of a group $G$ to a closed free
formula $\varphi_P$ with coefficients in $\mathbb Q(i)$. The input lists finitely many
generators and relator words, but $G$ need not be finite. The same formula works for every
integer $s\ge 1$:

$$
\varphi_P\text{ is true at size }s
\quad\Longleftrightarrow\quad
G\text{ has a nontrivial unitary representation of dimension }s.
$$

Here matrix variables range over Hermitian $s\times s$ complex matrices. A representation
is nontrivial if some group element does not act as the identity.

No algorithm decides, given a closed free formula $\varphi$ over $\mathbb Q(i)$, whether
there is any positive size at which $\varphi$ is true. In fact there is a computable sequence
$(\varphi_n)_{n\in\mathbb N}$ of such formulas for which the set

$$
\{n\in\mathbb N : \varphi_n\text{ is true at some size }s\ge 1\}
$$

is not recursive. In contrast, for each fixed $\varphi$ the set of positive sizes at which
it is true is recursive.

## Remarks

The source's claims beyond the statement above.

- For a fixed $\varphi$, the recursive size set is representable by a formula $\psi$ of Peano arithmetic. At each positive numeral $s$, PA proves $\psi(s)$ if $\varphi$ is true at size $s$ and proves $\neg\psi(s)$ otherwise. The existential sentence $\exists s\,\psi(s)$ can be independent of PA (Drescher, Netzer and Thom, Remark 2.2, p. 5) (not read; unverified).
- The obstruction to a projection theorem for free semialgebraic sets is algorithmic: even if quantifier-free equivalents always exist, one cannot both compute them and decide their truth at some positive size (Drescher, Netzer and Thom, paragraph following Remark 2.2, p. 5) (not read; unverified).

## Depends on

- [Finitely presented group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) and [group given by generators and relations](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Unitary finite-dimensional representation](../../../../RepresentationTheory/representations-of-groups/semisimple-representations/unitary-finite-dimensional-representation.md)
- [Free formulas and their truth at a matrix size](free-formulas-on-hermitian-matrix-tuples.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Homomorphisms out of a presented group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/universal-property-of-presented-groups.md)
- [Orthonormal bases in finite dimension](../../../../Analysis/hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md) and [unitary matrices](../../../../LinearAlgebra/matrix-algebra/unitary-between/is-unitary-between.md)
- [The quadratic form of a positive semidefinite matrix](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/dot-product-mul-vec-zero-iff.md)
- [Undecidability of nontrivial finite-dimensional unitary representations for finitely presented groups](bridson-wilton-sequence-for-unitary-representations.md)
- [Computable functions are closed under composition](../../../../TheoryOfComputation/computability/computable-functions-are-closed-under-composition.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Uniform elimination of a fixed matrix size from free sentences](uniform-elimination-of-a-fixed-matrix-size-from-free-sentences.md)

## Sources

The encoding and the reduction are derived here. The reference below gives the context for
the decision problem and the attribution of the remarks.

- T. Drescher, T. Netzer and A. Thom, *On projections of free semialgebraic sets*, Advances in Geometry 23(2) (2023), 207–214, doi:10.1515/advgeom-2022-0021 (not read; unverified). Numbering follows [arXiv:1709.08424v1](https://arxiv.org/abs/1709.08424v1), §2, Theorem 2.1 and its proof, p. 4, and Remark 2.2 and the following paragraph, p. 5 (not read; unverified).
