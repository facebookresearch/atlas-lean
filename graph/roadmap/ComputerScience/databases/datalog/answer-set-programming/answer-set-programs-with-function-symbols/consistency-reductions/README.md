# Consistency reductions

A finite safe normal program with function symbols has an answer set on a $\Sigma^1_1$-complete set of inputs. Gerlach, Carral and Hecher prove membership by looking for a recurrent computation, and hardness by encoding a recurrent tiling.

## Idea

The two reductions use infinity differently. In the membership argument a run can return to its start state indefinitely while building an infinite answer set. In the hardness argument the program generates the coordinates of a grid; an answer set must place the distinguished tile arbitrarily high in its first column.

## Statements

- [Completeness of answer-set consistency](consistency-completeness.md)
- [Recurrent runs on the empty word](recurrent-runs.md): the recurrence condition.
- [Start-state recurrence on empty input](start-state-recurrence.md): its complexity upper bound.
- [Active ground rules at a finite interpretation](active-ground-rules.md): the choices available to the search.
- [The search for an answer set by a recurrent run](answer-set-search.md): the machine construction and its proof obligation.
- [Recurring solutions of a tiling system](recurring-solutions.md)
- [Hardness of recurring tiling](recurring-tiling-hardness.md): the lower-bound problem.
- [The program of a tiling system](tiling-program.md)
- [Recurring tilings and answer sets of the tile program](tiling-program-correctness.md)

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, [“Finite Groundings for ASP with Functions: A Journey through Consistency”](https://doi.org/10.24963/ijcai.2024/375), IJCAI 2024, §3, pp. 3388–3389.
