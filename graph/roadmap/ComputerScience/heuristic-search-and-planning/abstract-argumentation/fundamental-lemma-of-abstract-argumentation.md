# Fundamental lemma of abstract argumentation

Let $\mathrm{AF}=(\mathrm{AR},\mathit{attacks})$ be an [argumentation framework](abstract-argumentation-framework.md), let $S$ be an admissible set of arguments and let $A, A'$ be arguments that are acceptable with respect to $S$. Then $S' = S \cup \{A\}$ is admissible, and $A'$ is acceptable with respect to $S'$.

## Proof

For the first part it suffices to show that $S'$ is conflict-free, since acceptability with respect to $S$ gives acceptability with respect to the larger set $S'$. Suppose not. Then some $B \in S'$ is attacked by $A$ or attacks $A$ (here $B = A$ is allowed). As $S$ is admissible and $A$ is acceptable with respect to $S$, in either case some $B' \in S$ attacks $B$ or attacks $A$. Since $S$ is conflict-free, $B'$ attacks $A$. But then, as $A$ is acceptable with respect to $S$, some $B'' \in S$ attacks $B'$, contradicting that $S$ is conflict-free. The second part holds because an argument acceptable with respect to $S$ is acceptable with respect to every superset of $S$.

## Depends on

- [Abstract argumentation frameworks and admissible sets](abstract-argumentation-framework.md)

## Proof depends on

None.

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §2.1: Lemma 10 (Fundamental Lemma) and its proof.
