# Invariance and persistence of reader and coverage densities

Consider the [interacting flow](extended-flow-with-interactions-and-drop-off.md) on $n$ sites with particle length $1\leq\ell\leq n$, positive hopping rates, nonnegative drop-off rates and $q,r>0$. This includes the [RFMEOD](ribosome-flow-model-of-extended-objects-with-drop-off.md) at $q=r=1$. Write $P$ for the coverage matrix and $x(t,a)$ for the solution of the differential equations with $x(0,a)=a$.

**Invariance (Proposition 1).** The set

$$H=\{x\in[0,1]^n:Px\in[0,1]^n\}$$

is compact and convex. For every $a\in H$, the solution remains in $H$ for all $t\geq 0$. If $a\in\partial H$, then $x(t,a)\in\operatorname{int}H$ for every $t>0$.

**Persistence (Proposition 2).** For each $\tau>0$ there is a compact convex set $H_\tau\subsetneq H$ containing $x(t,a)$ for all $a\in H$ and all $t\geq\tau$. There is a number $d=d(\tau)\in(0,1/2)$ such that for all these initial states and times and every $1\leq i\leq n$,

$$d\leq x_i(t,a)\leq 1-d,\qquad d\leq (Px(t,a))_i\leq 1-d.$$

## Depends on

- [Ribosome flow model of extended objects with drop-off](ribosome-flow-model-of-extended-objects-with-drop-off.md)
- [Extended flow with interactions and drop-off](extended-flow-with-interactions-and-drop-off.md)

## Sources

- A. Jain and A. K. Gupta, *Modeling transport of extended interacting objects with drop-off phenomenon*, PLOS ONE 17(5) (2022), e0267858, §3, Eqs. (10)–(11) and the description of $H$; §3.1, Propositions 1–2 and Eq. (12); §6, proof of Propositions 1–2 following Eqs. (35)–(38) for $q,r>0$. <https://journals.plos.org/plosone/article?id=10.1371/journal.pone.0267858>
