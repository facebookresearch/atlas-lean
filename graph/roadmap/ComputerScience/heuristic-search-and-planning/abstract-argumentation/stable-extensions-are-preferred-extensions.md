# Stable extensions: their characterization, and stable implies preferred

Let $\mathrm{AF}=(\mathrm{AR},\mathit{attacks})$ be an [argumentation framework](abstract-argumentation-framework.md). Recall that a conflict-free set $S$ of arguments is a [stable extension](abstract-argumentation-framework.md) if it attacks every argument that does not belong to $S$. Then:

1. a set $S$ is a stable extension if and only if $S = \{A : A \text{ is not attacked by } S\}$;
2. every stable extension is a preferred extension;
3. the converse fails: for $\mathrm{AR} = \{A\}$ with $A$ attacking $A$, the empty set is a preferred extension and is not stable, and this framework has no stable extension.

## Proof

For part 1, a conflict-free $S$ attacks every argument outside it exactly when every argument not attacked by $S$ lies in $S$, and a conflict-free set contains no argument attacked by itself, so it is contained in $\{A : A \text{ is not attacked by } S\}$; conversely, $S \subseteq \{A : A \text{ is not attacked by } S\}$ says exactly that $S$ is conflict-free, and $S \supseteq \{A : A \text{ is not attacked by } S\}$ says that $S$ attacks every argument outside it. For part 2, a stable extension $S$ is admissible: an attacker $B$ of a member of $S$ lies outside $S$, so it is attacked by $S$. If $S \subsetneq S'$ with $S'$ admissible, an argument of $S' \setminus S$ is attacked by $S \subseteq S'$, contradicting that $S'$ is conflict-free; so $S$ is maximal. For part 3, the only admissible set is $\emptyset$, which does not attack $A$.

## Depends on

- [Abstract argumentation frameworks and admissible sets](abstract-argumentation-framework.md)

## Proof depends on

None.

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §2.1: Lemma 14 (p. 328) and Lemma 15 with its counterexample (Definition 13 is the definition of a stable extension).
