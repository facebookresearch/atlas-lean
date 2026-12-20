# Deciding whether an answer set program is frugal is Π¹₁-hard

Under [computable many-one reductions](../../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md), deciding whether a finite safe normal logic program with function symbols is frugal is $\Pi^1_1$-hard for the class $\Pi^1_1$ of the [analytical hierarchy](../../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md). Fix a countable first-order signature with mutually disjoint, countably infinite sets of predicates of each arity, function symbols of each arity (with constants as nullary function symbols), and variables, together with a standard computable encoding of finite [safe normal programs](../../../safe-normal-program.md) over this signature as natural numbers. Every set in $\Pi^1_1$ is many-one reducible by a computable function to the set of codes of finite safe normal programs that are [frugal](../../../is-frugal.md). The linked analytical hierarchy page supplies the class $\Pi^1_1$, not its injective 1-reduction convention for hardness.

## Depends on

- [Safe normal program](../../../safe-normal-program.md)
- [Frugality](../../../is-frugal.md)
- [Analytical hierarchy](../../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md), for the class $\Pi^1_1$ (not its 1-reduction convention for hardness)
- [Mapping reductions are computed by multi-stack machines](../../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Checking whether a tiling system admits a recurring solution is Σ¹₁-hard](recurring-tiling-is-sigma11-hard.md)
- [The tiling encoding program is frugal iff the tiling system has no recurring solution](tiling-program-frugal-iff-no-recurring-solution.md)

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, "Finite Groundings for ASP with Functions: A Journey through Consistency", in *Proceedings of the Thirty-Third International Joint Conference on Artificial Intelligence (IJCAI-24)*, 2024, pp. 3386–3394, <https://doi.org/10.24963/ijcai.2024/375>: Section 4.1, Theorem 3 and its proof sketch, p. 3389; expanded proof in arXiv:2405.15794v1, <https://arxiv.org/abs/2405.15794v1>, Appendix C.2, Lemma 11.
