# Uniform computational ability

Let $A\subseteq I$ be a coalition in a model template $\mathcal M$ with player set $I$. Let $\varphi$ be an LTL formula over its propositions and $\mathcal C$ a class of time bounds $f:\mathbb N^2\to\mathbb N$.

For a tuple $S$ of general computational strategies, define $T_S(n,i)$ to be the supremum of the numbers of machine steps taken to output one action, over all of the following choices:

- a member $a\in A$;
- a game $M\in\mathcal M$ whose encoding has length $n$;
- a nonempty observation word for $a$ in $M$ whose encoding has length $i$.

The run counted is that of $S_a$ on the two encodings. This takes the worst time among members, not their sum. By convention an empty supremum is zero, including for the empty coalition.

The coalition has *uniform $\mathcal C$-ability* for $\varphi$ exactly when there are a single tuple $S$ for $A$ and a single bound $f\in\mathcal C$ such that:

1. $T_S(n,i)\le f(n,i)$ for all $n,i\in\mathbb N$;
2. in every $M\in\mathcal M$, every outcome of the tuple with first inputs fixed to $M$ satisfies $\varphi$ from position zero, using the valuation of $M$.

## Depends on

- [Model templates for computational strategies](model-templates-for-computational-strategies.md)
- [Computational strategies and their outcomes](computational-strategies-and-outcomes.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on runs](../../../../Logic/temporal-logic/linear-temporal-logic/satisfies-2.md)

## Proof depends on

None.

## Sources

- Catalin Dima and Wojciech Jamroga, *Computationally Feasible Strategies*, AAMAS 2023, version read: [arXiv:2310.17234v1](https://arxiv.org/pdf/2310.17234v1), §2 (PDF p. 2, LTL); §3.2, Definition 3.6 (PDF p. 3, outcomes); §§3.3–3.4, Definitions 3.8, 3.9 and 3.11 (PDF p. 4, encoded lengths, coalition time and uniform ability).
