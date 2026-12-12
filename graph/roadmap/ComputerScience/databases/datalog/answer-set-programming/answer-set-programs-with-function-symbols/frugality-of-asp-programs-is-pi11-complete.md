# Deciding whether an answer set program is frugal is Π¹₁-complete

Deciding whether a normal program with function symbols has only finite answer sets is $\Pi^1_1$-complete, so it is not arithmetical.

**Theorem.** The set of finite normal programs with function symbols all of whose [answer sets](answer-sets-of-normal-programs.md) are finite (*frugal* programs) is $\Pi^1_1$-complete.

## Depends on

- [Answer sets of normal programs with function symbols](answer-sets-of-normal-programs.md)
- [The analytical hierarchy, including the complementary classes $\Sigma^1_1$ and $\Pi^1_1$](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Start-state recurrence on empty input](consistency-reductions/start-state-recurrence.md)
- [Hardness of recurring tiling](consistency-reductions/recurring-tiling-hardness.md)
- [The program of a tiling system](consistency-reductions/tiling-program.md)
- [Recurring tilings and answer sets of the tile program](consistency-reductions/tiling-program-correctness.md)

## Expansion

*Membership.* The source proposes halting, instead of looping, when the search reaches a finite answer set. To use the complement of the [start-state recurrence bound](consistency-reductions/start-state-recurrence.md), supply a source-verified construction whose recurrent runs characterize the existence of an infinite answer set. Changing the finite-answer-set branch alone does not settle this obligation.

*Hardness.* The program $P_{\mathfrak T}$ built from a tiling system in the consistency proof has an infinite answer set (so is not frugal) if $\mathfrak T$ has a recurring solution, and no answer set at all (so is frugal) otherwise. Hence frugality is $\Pi^1_1$-hard.

For [frugal programs, consistency is semi-decidable](consistency-of-frugal-asp-programs.md): an answer set, if one exists, is finite and can be found by enumeration.

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, "Finite Groundings for ASP with Functions: A Journey through Consistency", in *Proceedings of the Thirty-Third International Joint Conference on Artificial Intelligence (IJCAI 2024)*, 2024, pp. 3386–3394, <https://doi.org/10.24963/ijcai.2024/375>; read as arXiv:2405.15794v1, <https://arxiv.org/abs/2405.15794v1>: Theorem 3 in Section 4.1, with its proof sketch there and in the appendix, in the numbering of that version.
