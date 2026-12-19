# Hardness of recurring tiling

Given a finite [tiling system](recurring-solutions.md) with a designated tile $t_0$ and horizontal and vertical incompatibility relations, deciding whether it admits a tiling of $\mathbb N\times\mathbb N$ with $t_0$ occurring infinitely often in the first column is [$\Sigma^1_1$](../../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)-hard.

## Depends on

- [Computable many-one reductions](../../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Recurring solutions of a tiling system](recurring-solutions.md)
- [The analytical hierarchy and its first existential level](../../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

Gerlach, Carral and Hecher invoke Harel's Theorem 6.4 rather than proving it in their paper. An expansion of this proof should identify the source problem and construction in Harel's hardness proof, with the precise recurrence and boundary conventions. Ordinary quadrant tileability without a recurrence condition is not the claim.

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, [“Finite Groundings for ASP with Functions: A Journey through Consistency”](https://doi.org/10.24963/ijcai.2024/375), IJCAI 2024, §3.2, Proposition 2 and footnote 4, p. 3388. They use only hardness and note that the original result gives completeness.
- David Harel, [“Effective transformations on infinite trees, with applications to high undecidability, dominoes, and fairness”](https://doi.org/10.1145/4904.4993), *J. ACM* 33(1), 224–248 (1986), Theorem 6.4, as cited by Proposition 2.
