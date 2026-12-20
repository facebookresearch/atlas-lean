# Checking whether a tiling system admits a recurring solution is Σ¹₁-hard

Under [computable many-one reductions](../../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md), checking whether a finite [tiling system](recurring-tiling-system.md) admits a recurring solution is $\Sigma^1_1$-hard for the class $\Sigma^1_1$ of the [analytical hierarchy](../../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md). Fix a standard computable encoding of finite tiling systems $\mathfrak{T} = \langle T, \mathit{HI}, \mathit{VI}, t_0 \rangle$ as natural numbers. Every set in $\Sigma^1_1$ is many-one reducible by a computable function to the set of codes of finite tiling systems admitting a recurring solution. The linked analytical hierarchy page supplies the class $\Sigma^1_1$, not its injective 1-reduction convention for hardness.

## Depends on

- [Recurring solutions of a tiling system](recurring-tiling-system.md)
- [Analytical hierarchy](../../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md), for the class $\Sigma^1_1$ (not its 1-reduction convention for hardness)
- [Mapping reductions are computed by multi-stack machines](../../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Gerlach, Carral and Hecher (IJCAI 2024, Section 3.2, Proposition 2, footnote 4, p. 3388) note that the original theorem of Harel (1986, Theorem 6.4) (not read; unverified) gives $\Sigma^1_1$-completeness rather than only hardness.

## Expansion

Gerlach, Carral and Hecher invoke this lower bound without proof, citing Harel (1986, Theorem 6.4) (not read; unverified). A good expansion reads Harel (1986) first-hand and breaks down the reduction establishing $\Sigma^1_1$-hardness of recurring solutions of tiling systems together with its intermediate constructions and lemmas.

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, "Finite Groundings for ASP with Functions: A Journey through Consistency", in *Proceedings of the Thirty-Third International Joint Conference on Artificial Intelligence (IJCAI-24)*, 2024, pp. 3386–3394, <https://doi.org/10.24963/ijcai.2024/375>: Section 3.2, Proposition 2 and footnote 4, p. 3388 (identical numbering in arXiv:2405.15794v1, <https://arxiv.org/abs/2405.15794v1>).
- David Harel, "Effective transformations on infinite trees, with applications to high undecidability, dominoes, and fairness", *Journal of the ACM* 33(1), 1986, pp. 224–248, <https://doi.org/10.1145/4904.4993>, Theorem 6.4 (not read; unverified), as cited in Proposition 2 above.
