# Well-founded argumentation frameworks have exactly one complete extension

Let $\mathrm{AF}$ be a *well-founded* [argumentation framework](abstract-argumentation-framework.md), that is, one with no infinite sequence $A_0, A_1, \dots$ of arguments such that $A_{i+1}$ attacks $A_i$ for all $i$. Then $\mathrm{AF}$ has exactly one [complete extension](complete-extensions-are-the-fixed-points-of-the-characteristic-function.md), and it is the [grounded](grounded-extension-is-the-least-complete-extension.md), a preferred and a stable extension.

## Proof

Suppose the grounded extension $\mathrm{GE}$ is not stable, so that $S = \{A \in \mathrm{AR} \setminus \mathrm{GE} : A \text{ is not attacked by } \mathrm{GE}\}$ is nonempty. Each $A \in S$ is not acceptable with respect to $\mathrm{GE}$, since otherwise it would belong to the fixed point $\mathrm{GE}$; so some $B$ attacks $A$ and is not attacked by $\mathrm{GE}$. Then $B \notin \mathrm{GE}$, since $A$ is not attacked by $\mathrm{GE}$, so $B \in S$: each argument of $S$ is attacked by an argument of $S$, which gives an infinite attack sequence, a contradiction. Hence $\mathrm{GE}$ is stable, so it is a preferred extension, since every stable extension is preferred. A complete extension $E$ contains the least complete extension $\mathrm{GE}$, and is conflict-free while $\mathrm{GE}$ attacks every argument outside $\mathrm{GE}$; so $E = \mathrm{GE}$.

## Depends on

- [Abstract argumentation frameworks and admissible sets](abstract-argumentation-framework.md)
- [Complete extensions are the conflict-free fixed points of the characteristic function](complete-extensions-are-the-fixed-points-of-the-characteristic-function.md)
- [Every argumentation framework has a preferred extension; stable extensions are preferred](argumentation-frameworks-have-preferred-extensions.md)
- [The grounded extension is the least complete extension](grounded-extension-is-the-least-complete-extension.md)

## Proof depends on

- [The grounded extension is the least complete extension](grounded-extension-is-the-least-complete-extension.md)
- [Every argumentation framework has a preferred extension; stable extensions are preferred](argumentation-frameworks-have-preferred-extensions.md)

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §2.3: Definition 29 and Theorem 30 with its proof (the argument that the grounded extension is stable); the uniqueness step is not spelled out in the source.
