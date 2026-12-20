# Shapley value of a database fact

Let $F$ be a type of facts with decidable equality, for example the facts over a fixed schema.
A database is a finite subset of $F$, and a numerical query $\alpha$ assigns a real number to each database.
Take finite sets $D_x$ of exogenous facts and $D_n$ of endogenous facts, and put $D = D_x \cup D_n$.
This definition does not require the sets to be disjoint.

The players are the endogenous facts $D_n$. In their cooperative game, the worth of a coalition
$E \subseteq D_n$ is $v(E) = \alpha(E \cup D_x) - \alpha(D_x)$.
For $f \in D_n$, the **Shapley value of the fact** $f$ is the value assigned to $f$ by
[Shapley's formula](../../../GameTheory/cooperative-games/shapley-value/shapley-formula.md):

$$
\mathrm{Shapley}(D,\alpha,f) = \sum_{f \in S \subseteq D_n}
\frac{(|S|-1)!\,(|D_n|-|S|)!}{|D_n|!}\,\bigl(v(S)-v(S\setminus\{f\})\bigr).
$$

If $D_n$ is empty there is no fact $f$ to evaluate.

## Background

- [Cooperative game with transferable utility](../../../GameTheory/cooperative-games/shapley-value/coop-game.md)
- [The game of a numerical query on the endogenous facts](../shapley-value-of-facts/fact-game.md)
- [Answers of a conjunctive query](../conjunctive-queries-and-join-processing/conjunctive-queries/answers-of-a-conjunctive-query.md)
- [A Boolean query as a numerical query](../shapley-value-of-facts/boolean-query-value.md)

## Remarks

The following pages cover the monotone case and a non-monotone example.

- [Boolean games of monotone queries are simple](../shapley-value-of-facts/fact-game-boolean-query-value-is-simple.md)
- [Shapley–Shubik index as a pivot count](../../../GameTheory/cooperative-games/voting-games-and-pivotal-power/shapley-formula-eq-card-pivotal-orders-d.md)
- [A negative marginal contribution](../shapley-value-of-facts/fact-game-is-empty-marginal.md)
- [A negative Shapley value](../shapley-value-of-facts/fact-shapley-value-is-empty.md)

## Sources

- E. Livshits, L. Bertossi, B. Kimelfeld and M. Sebag, [*The Shapley Value of Tuples in Query Answering*](https://arxiv.org/pdf/1904.08679v5), *Logical Methods in Computer Science* 17(3), article 22 (2021), §2, pp. 22:4–22:7 (facts, numerical queries and formula (2.3)), and Definition 3.1, p. 22:7 (the game and the value of a fact). Conference version: ICDT 2020 (not read; unverified).
