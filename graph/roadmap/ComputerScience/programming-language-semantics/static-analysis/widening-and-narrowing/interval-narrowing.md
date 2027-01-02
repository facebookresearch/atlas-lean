# Narrowing on nested integer intervals

In the integer interval lattice $\mathcal I(\mathbb Z)$, write $\bot$ for the empty interval and order intervals by inclusion. The *standard interval narrowing* $I\mathbin{\Delta}J$ takes an outer interval $I$ and an inner interval $J\subseteq I$.

For $J=\bot$ the value is $\bot$, including when $I=\bot$. Otherwise write $I=[a,b]$ and $J=[c,d]$, with $a\le c\le d\le b$. Lower endpoints are integers or $-\infty$ and upper endpoints are integers or $+\infty$. Put

$$
I\mathbin{\Delta}J=[\ell,u],\qquad
\ell=\begin{cases}c & a=-\infty,\\ a & a\in\mathbb Z,\end{cases}
\qquad
u=\begin{cases}d & b=+\infty,\\ b & b\in\mathbb Z.\end{cases}
$$

## Depends on

- [Interval abstract domain and Galois insertion](../../abstract-interpretation/numerical-abstract-domains/interval-abstract-domain-and-galois-connection.md)

## Proof depends on

Definition only.

## Sources

- G. Amato, S. Di Nardo Di Maio, M. C. Meo and F. Scozzari, [*Descending chains and narrowing on template abstract domains*](https://www.sci.unich.it/~amato/papers/actainf16.pdf), Acta Informatica 55 (2018), §1, pp. 3–5 of the accepted manuscript, for the domain, the restriction to nested arguments and the formula including the empty interval.
- P. Cousot and R. Cousot, [*Comparing the Galois Connection and Widening/Narrowing Approaches to Abstract Interpretation*](https://cs.nyu.edu/~pcousot/publications.www/CousotCousot-PLILP-92-LNCS-n631-p269--295-1992.pdf), PLILP 1992, Example 5, p. 271, and Example 11, (14), p. 276, for the endpoints and the rule on these arguments.
