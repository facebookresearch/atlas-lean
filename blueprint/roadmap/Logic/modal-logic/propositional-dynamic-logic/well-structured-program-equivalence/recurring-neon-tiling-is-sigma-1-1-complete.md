# Recurring neon tiling of the quadrant is Σ¹₁-complete

Consider the following problem. An instance is a [quadrant tiling instance](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) $(T, H, V)$, with a start tile $T_0 \in T$ and a subset $N \subseteq T$ of *neon* tiles. The question is whether there is a solution $\tau : \mathbb{N} \times \mathbb{N} \to T$ of $(T, H, V)$ with $\tau(0, 0) = T_0$ such that $\tau^{-1}(N) \cap \{(i, i) \mid i \in \mathbb{N}\}$ is infinite, that is, such that the diagonal contains infinitely many neon tiles. Instances are identified with natural numbers through a computable coding. This problem is [$\Sigma^1_1$-complete under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md): it is in $\Sigma^1_1$, a class of the [analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md), and every problem in $\Sigma^1_1$ many-one reduces to it.

## Remarks

The source states: "Tiling Fact 1. The following problem is $\Sigma^1_1$-complete. Given a finite set of tiles $\mathcal{T}$ with distinguished subset $\mathcal{N}$ of “neon” tiles. Is there is a tiling of the plane $\tau$ in which $\tau(0, 0) = T_0$ and that $\tau^{-1}(\mathcal{N}) \cap \{(i, i) \mid i \in \omega\}$ is infinite (that is, the diagonal contains infinitely many neon tiles)." (p. 3).

It defines: "A finite set of square tiles is a finite set $\mathcal{T} = \{T_0, \dots, T_{k-1}\}$ of “tiles” endowed with a pair of binary “edge” relations $\sim_h$ (horizontal) and $\sim_v$ (vertical). We interpret $T_i \sim_h T_j$ to mean that tile $T_i$ can be placed on the left of tile $T_j$ in a horizontal row. Likewise $T_i \sim_v T_j$ is interpreted to mean that $T_i$ can be placed beneath $T_j$ in a vertical column." (p. 3), and: "Consider the non-negative integer lattice $\omega \times \omega$ endowed with relations $\sim_h$ and $\sim_v$ defined by $(i, j) \sim_h (i + 1, j)$ and $(i, j) \sim_v (i, j + 1)$ for all $i, j \ge 0$ (here of course, lattice is referring to square grids rather than ordered sets). A tiling of the positive quadrant of the plane (henceforth, a tiling of the plane) is a function from $\omega \times \omega$ into $\mathcal{T}$ that preserves the relations $\sim_h$ and $\sim_v$." (p. 3).

## Depends on

- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Sources

- R. Goldblatt and M. Jackson, "Well-structured program equivalence is highly undecidable", *ACM Transactions on Computational Logic* 13(3), Article 26, 2012, doi:[10.1145/2287718.2287726](https://doi.org/10.1145/2287718.2287726); read as [arXiv:1103.1433v1](https://arxiv.org/abs/1103.1433v1), whose page numbers are used: Section 3, pp. 3–4 (finite sets of square tiles, tilings of the plane, and Tiling Fact 1 with the source's proof sketch, which reduces to it the problem, $\Sigma^1_1$-complete by D. Harel, "Effective transformations on infinite trees with applications to high undecidability, dominoes and fairness", *Journal of the ACM* 33 (1986), 224–248, p. 233, of whether a nondeterministic Turing machine started on a blank tape returns to its initial state infinitely often).
