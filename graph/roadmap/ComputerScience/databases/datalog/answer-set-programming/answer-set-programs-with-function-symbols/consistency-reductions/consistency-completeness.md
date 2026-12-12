# Completeness of answer-set consistency

The decision problem whose input is a finite safe normal logic program with function symbols and whose yes-instances are the programs admitting an [answer set](../answer-sets-of-normal-programs.md) is $\Sigma^1_1$-complete in the [analytical hierarchy](../../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md). Here completeness means membership and hardness under [computable many-one reductions](../../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md). Answer sets need not be finite.

## Proof sketch

For hardness, Gerlach, Carral and Hecher reduce [recurring tiling](recurring-tiling-hardness.md) to consistency: the [tile program has an answer set exactly when the tiling system has a recurring solution](tiling-program-correctness.md).

## Depends on

- [Answer sets of normal programs with function symbols](../answer-sets-of-normal-programs.md)
- [The analytical hierarchy and its first existential level](../../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [Computable many-one reductions](../../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Hardness of recurring tiling](recurring-tiling-hardness.md)
- [Recurring tilings and answer sets of the tile program](tiling-program-correctness.md)

## Expansion

Supply a source-verified proof of membership in $\Sigma^1_1$ and link its prerequisites. The [upper bound for start-state recurrence](start-state-recurrence.md) is a bound for a different decision problem; it is not itself the missing reduction from consistency.

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, [“Finite Groundings for ASP with Functions: A Journey through Consistency”](https://doi.org/10.24963/ijcai.2024/375), IJCAI 2024, §§2–3, pp. 3387–3388, Theorem 1. The paragraph following the theorem credits earlier proofs to Marek, Nerode and Remmel (1994), Corollary 5.12, and Dantsin, Eiter, Gottlob and Voronkov (2001), Theorem 5.9. For the tiling reduction see §3.2 and Appendix B.2 of [the extended version](https://arxiv.org/abs/2405.15794v1).
