# Stable models correspond to stable extensions of the program's argumentation framework

Stable model semantics and stable argumentation semantics agree for the framework generated from a normal logic program by negation as possibly infinite failure.

Let $P$ be a first-order normal logic program and let $M$ be a Herbrand interpretation, a set of ground atoms. Write $C_M$ for the set of ground atoms not in $M$, and $\neg C_M=\{\neg a:a\in C_M\}$. Recall that $M$ is a *stable model* of $P$ when it is the least Herbrand model of the program obtained from $G_P$ by deleting every clause whose body contains $\neg b$ with $b\in M$, then deleting all remaining negative body literals.

**Theorem.** $M$ is a stable model of $P$ if and only if there is a stable extension $E$ of $\mathrm{AF}_{\mathrm{pif}}(P)$ such that

$$
M\cup\neg C_M=\{k:(K,k)\in E\text{ for some support }K\}.
$$

For a finite ground normal program this is the usual Gelfond–Lifschitz reduct definition. In particular, the program $p\leftarrow\neg p$ has no stable model, while its framework still has the empty preferred extension, which is not stable.

## Depends on

- [Logic programs as argumentation under negation as possibly infinite failure](arguments-from-logic-programs-under-possibly-infinite-failure.md)
- [Every argumentation framework has a preferred extension; stable extensions are preferred](existence-of-preferred-extensions.md)
- [Answer sets of normal programs with function symbols](../../databases/datalog/answer-set-programming/answer-set-programs-with-function-symbols/answer-sets-of-normal-programs.md)

## Proof depends on

- [Logic programs as argumentation under negation as possibly infinite failure](arguments-from-logic-programs-under-possibly-infinite-failure.md)
- [Every argumentation framework has a preferred extension; stable extensions are preferred](existence-of-preferred-extensions.md)
- [Answer sets of normal programs with function symbols](../../databases/datalog/answer-set-programming/answer-set-programs-with-function-symbols/answer-sets-of-normal-programs.md)

## Expansion

For a stable model $M$, take $E$ to be the arguments whose supports are contained in $\neg C_M$. A conclusion belongs to $M\cup\neg C_M$ exactly when some such argument concludes it, and an argument lies in $E$ exactly when it is not attacked by $E$. The characterization of stable extensions on the linked page then gives both directions.

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §4.3.1: the definition of stable models and Theorem 49 (p. 344); §2.1, Lemma 14 (stable extensions).
