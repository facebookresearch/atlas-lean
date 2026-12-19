# Consistency reductions

Deciding whether a finite safe normal program with function symbols has an answer set is $\Sigma^1_1$-complete. The hardness proof encodes a tiling of the infinite quadrant as an answer set. Membership is a separate part of the theorem.

## Idea

The hardness construction generates the two coordinates of a grid with a successor function. An answer set must put one tile at each position, respect the neighbor constraints, and place the distinguished tile arbitrarily high in the first column.

For membership, Gerlach, Carral and Hecher propose a search that extends a set of proven atoms by choosing a violated ground rule, adding its head, and recording its negative body. The proposed machine loops on its start state on finding an answer set; otherwise it visits that state when the rules active at an earlier checkpoint are satisfied. Definition 1 tests for conflicting literals at step 2, but its last step returns to step 3. The test therefore does not enforce the disjointness used by the converse argument in Appendix B.1. The upper bound for recurrent runs does not establish membership for answer-set consistency without a valid reduction.

## Statements

- [Completeness of answer-set consistency](consistency-completeness.md)
- [Recurrent runs on the empty word](recurrent-runs.md): the recurrence condition.
- [Start-state recurrence on empty input](start-state-recurrence.md): its complexity upper bound.
- [Active ground rules at a finite interpretation](active-ground-rules.md): the choices in the proposed search.
- [Recurring solutions of a tiling system](recurring-solutions.md)
- [Hardness of recurring tiling](recurring-tiling-hardness.md): the lower-bound problem.
- [The program of a tiling system](tiling-program.md)
- [Recurring tilings and answer sets of the tile program](tiling-program-correctness.md)

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, [“Finite Groundings for ASP with Functions: A Journey through Consistency”](https://doi.org/10.24963/ijcai.2024/375), IJCAI 2024, §3, pp. 3388–3389; [arXiv:2405.15794v1](https://arxiv.org/abs/2405.15794v1), Appendix B.1, especially the disjointness used in the proof of Lemma 7.
