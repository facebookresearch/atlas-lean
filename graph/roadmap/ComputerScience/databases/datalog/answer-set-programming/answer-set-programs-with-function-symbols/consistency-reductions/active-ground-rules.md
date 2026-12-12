# Active ground rules at a finite interpretation

Let $P$ be a finite safe normal [program with function symbols](../answer-sets-of-normal-programs.md). For a set $I$ of ground atoms, $\mathrm{Active}_I(P)$ is the set of rules in the grounding of $P$ that $I$ does not satisfy. Gerlach, Carral and Hecher state that for finite $I$ the set $\mathrm{Active}_I(P)$ is finite and computable from the input.

## Depends on

- [Grounding a safe program and satisfaction of a ground rule by an interpretation](../answer-sets-of-normal-programs.md)

## Proof depends on

The source states finiteness and computability immediately before Definition 1. An expansion should specify the effective enumeration of these violated instances from a finite interpretation, including headless constraints and rules with no variables.

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, [“Finite Groundings for ASP with Functions: A Journey through Consistency”](https://doi.org/10.24963/ijcai.2024/375), IJCAI 2024, §2 and §3.1, paragraph between Proposition 1 and Definition 1, pp. 3387–3388.
