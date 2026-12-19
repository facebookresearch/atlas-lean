# Start-state recurrence on empty input

Given a nondeterministic Turing machine $M$ with start state $q_0$, ask whether **some** run of $M$ on the empty word visits $q_0$ infinitely many times. The set of yes-instances belongs to [$\Sigma^1_1$](../../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md).

## Depends on

- [Recurrent runs on the empty word](recurrent-runs.md)
- [The analytical hierarchy and its first existential level](../../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

Gerlach, Carral and Hecher cite Harel's result for the complement. To expand this proof, specify Harel's machine and run model and identify the proof prerequisites of Corollary 6.2. The bound here concerns recurrence, not halting or finite-word acceptance.

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, [“Finite Groundings for ASP with Functions: A Journey through Consistency”](https://doi.org/10.24963/ijcai.2024/375), IJCAI 2024, §3.1, Proposition 1 and footnote 3, p. 3388. They state the membership form and note that the original result gives $\Pi^1_1$-completeness for the complement.
- David Harel, [“Effective transformations on infinite trees, with applications to high undecidability, dominoes, and fairness”](https://doi.org/10.1145/4904.4993), *J. ACM* 33(1), 224–248 (1986), Corollary 6.2, as cited by Proposition 1.
