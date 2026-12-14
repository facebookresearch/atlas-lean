# Stable models correspond to stable extensions of the program's argumentation framework

Stable model semantics and stable argumentation semantics agree for the framework generated from a finite first-order normal logic program by negation as possibly infinite failure.

Let $P$ be a finite first-order normal logic program, let $G_P$ be the set of its ground instances over the Herbrand universe, and let $M$ be a Herbrand interpretation, a set of ground atoms. The *Gelfond–Lifschitz reduct* $G_P^M$ deletes every clause whose body contains a negative literal $\neg b$ with $b\in M$, then deletes every remaining negative body literal. The interpretation $M$ is a *stable model* of $P$ when it is the least Herbrand model of $G_P^M$. Write $C_M$ for the set of ground atoms not in $M$, and $\neg C_M=\{\neg a:a\in C_M\}$.

**Theorem.** $M$ is a stable model of $P$ if and only if there is a stable extension $E$ of $\mathrm{AF}_{\mathrm{pif}}(P)$ such that

$$
M\cup\neg C_M=\{\ell:(K,\ell)\in E\text{ for some }K\}.
$$

## Depends on

- [Logic programs as argumentation under negation as possibly infinite failure](arguments-from-logic-programs-under-possibly-infinite-failure.md)
- [Every argumentation framework has a preferred extension; stable extensions are preferred](existence-of-preferred-extensions.md)
- [Least Herbrand model of a definite logic program](../../programming-language-semantics/effects-modules-and-logic-programming/least-herbrand-model-of-a-definite-logic-program.md)

## Proof depends on

- [Logic programs as argumentation under negation as possibly infinite failure](arguments-from-logic-programs-under-possibly-infinite-failure.md)
- [Every argumentation framework has a preferred extension; stable extensions are preferred](existence-of-preferred-extensions.md)
- [Least Herbrand model of a definite logic program](../../programming-language-semantics/effects-modules-and-logic-programming/least-herbrand-model-of-a-definite-logic-program.md)

## Proof outline

For a stable model $M$, let $E$ consist of all arguments $(K,\ell)$ in $\mathrm{AR}_{\mathrm{pif}}(P)$ with $K\subseteq\neg C_M$, including the singleton negative arguments. By Lemma 14 it suffices to check that $E$ is exactly the set of arguments not attacked by $E$; the definition of attack and the least-model property of the reduct give this equality and the displayed conclusion set. Conversely, if $E$ is stable with that conclusion set, every argument in $E$ has its assumptions in $\neg C_M$, and every atom in $M$ has a finite derivation in the reduct. Stability supplies all and only the atoms in the reduct's least Herbrand model, so $M$ is stable.

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §4.3.1: the Gelfond–Lifschitz definition of stable models and Theorem 49 with its proof (p. 344); §2.1, Lemma 14 (p. 328; characterization of stable extensions).
