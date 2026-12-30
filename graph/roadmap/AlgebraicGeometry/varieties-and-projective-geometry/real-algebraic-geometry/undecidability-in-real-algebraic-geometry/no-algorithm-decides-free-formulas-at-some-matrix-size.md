# No algorithm decides whether a free formula holds at some matrix size

No algorithm [decides](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), given a closed [free formula](free-formulas-on-hermitian-matrix-tuples.md), whether it is true at some size $s \ge 1$. There is even a recursively enumerable sequence $(\varphi_i)_{i \in \mathbb N}$ of closed free formulas for which no algorithm decides, given $i$, whether $\varphi_i$ is true at some size. By contrast, for each fixed closed free formula $\varphi$, the set of sizes $s$ at which $\varphi$ is true is recursive.

## Remarks

The source's claims beyond the statement above. Every recursive set of sizes is representable in Peano arithmetic, so for each closed free formula $\varphi$ some arithmetic formula $\psi$ satisfies: $\mathrm{PA} \vdash \psi(s)$ when $\varphi$ is true at size $s$, and $\mathrm{PA} \vdash \neg\psi(s)$ otherwise; the sentence $\exists s\, \psi(s)$ is then sometimes independent of PA (Remark 2.2, p. 5). The source states, without proof, that the theorem obstructs a projection theorem for free semialgebraic sets: even if every free formula were equivalent to a quantifier-free one, such equivalents could not be found by an algorithm, or would themselves be undecidable in that sense (§2, p. 5).

## Depends on

- [Free formulas and their truth at a matrix size](free-formulas-on-hermitian-matrix-tuples.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of nontrivial finite-dimensional unitary representations for finitely presented groups](bridson-wilton-sequence-for-unitary-representations.md)
- [Quantifier elimination over the reals](../../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/qe.md)
- [Quantifier elimination yields quantifier-free formulas](../../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/is-qf-qe.md)
- [Quantifier elimination preserves truth](../../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/holds-qe.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)

## Expansion

A good expansion adds pages for:

- the computable translation of a closed free formula at a given size into a sentence of the language of ordered rings that holds over the reals exactly when the free formula is true at that size;
- the decidability of the first-order theory of the ordered field of real numbers;
- a computable map sending each finite presentation of a group to a closed free formula that is true at size $s$ exactly when the group admits a nontrivial unitary representation of dimension $s$.

## Sources

- T. Drescher, T. Netzer and A. Thom, *On projections of free semialgebraic sets*, Advances in Geometry 23(2) (2023), 207–214, doi:10.1515/advgeom-2022-0021 (not read; unverified); read in arXiv:1709.08424v1, whose numbering is used: §2, Theorem 2.1 with its proof, p. 4, and Remark 2.2 with the paragraph after it, p. 5. <https://arxiv.org/abs/1709.08424v1>
