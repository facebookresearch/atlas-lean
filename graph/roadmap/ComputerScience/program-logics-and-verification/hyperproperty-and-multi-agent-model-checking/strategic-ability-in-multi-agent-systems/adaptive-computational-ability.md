# Adaptive computational ability

Let $A\subseteq I$ be a coalition in a model template $\mathcal M$ with player set $I$. Let $\varphi$ be an LTL formula over its propositions and $\mathcal C$ a class of time bounds $f:\mathbb N^2\to\mathbb N$.

A *strategy mapping* $F$ assigns to each game $M\in\mathcal M$ a tuple $F(M)$ of computational strategies for $A$ in that game. The choice of machines may depend on $M$; there is no requirement for an algorithm selecting them. Each machine takes only an observation word as input.

For $T_F(n,i)$ take the supremum of the step counts of $F(M)_a$ on encoded observation words, over $a\in A$, games of size $n$ and nonempty words of $i$ observations for $a$ in those games. Here size counts states, transitions and indistinguishability pairs summed over the respective tables; $i$ counts observations, not symbols on the tape. This page takes the supremum in $\mathbb N\cup\{\infty\}$ with empty supremum zero, including when $A$ is empty.

The coalition has *adaptive $\mathcal C$-ability* for $\varphi$ exactly when some strategy mapping $F$ and some $f\in\mathcal C$ satisfy both requirements:

1. $T_F(n,i)\le f(n,i)$ for all $n,i\in\mathbb N$;
2. for each $M\in\mathcal M$, all outcomes of $F(M)$ satisfy $\varphi$ from position zero under the valuation of $M$.

## Depends on

- [Model templates for computational strategies](model-templates-for-computational-strategies.md)
- [Computational strategies and their outcomes](computational-strategies-and-outcomes.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on runs](../../../../Logic/temporal-logic/linear-temporal-logic/satisfies-2.md)

## Proof depends on

None.

## Sources

- Catalin Dima and Wojciech Jamroga, *Computationally Feasible Strategies*, AAMAS 2023, version read: [arXiv:2310.17234v1](https://arxiv.org/pdf/2310.17234v1), §2 (PDF p. 2, LTL); §3.2, Definitions 3.3, 3.5 and 3.6 (PDF p. 3, individual machines and outcomes); §4.1, Definitions 4.1–4.3 (PDF pp. 5–6, mappings, abstract sizes and adaptive ability).
