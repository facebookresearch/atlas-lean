# Recurrent runs on the empty word

For a nondeterministic Turing machine $M$ with designated start state $q_0$, the recurrence test asks for an infinite run on the empty word whose state sequence [visits $q_0$ infinitely often](../../../../../../Logic/temporal-logic/model-checking-algorithms/visits-infinitely-often.md): for every time bound $n$ the state is $q_0$ at some time $j\ge n$. It is one run that must make all these visits, not a different finite run for each bound.

## Depends on

- [Infinite visits along a state sequence](../../../../../../Logic/temporal-logic/model-checking-algorithms/visits-infinitely-often.md)

## Proof depends on

No proof is needed for the recurrence condition itself.

## Expansion

Specify the underlying nondeterministic machine, the empty-input initial configuration and the one-step relation for runs in Harel's setting. The accepting states of a finite-word recognition model do not by themselves specify this test.

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, [“Finite Groundings for ASP with Functions: A Journey through Consistency”](https://doi.org/10.24963/ijcai.2024/375), IJCAI 2024, §3.1, Proposition 1, p. 3388, gives the empty-word start-state recurrence test, citing David Harel, [“Effective transformations on infinite trees, with applications to high undecidability, dominoes, and fairness”](https://doi.org/10.1145/4904.4993), Corollary 6.2.
