# Periodic pendulum forcing map

Fix $T>0$. Let $X_T$ consist of real $C^2$ functions $u$ on $\mathbb R$ with $u(t+T)=u(t)$ for every $t$, and let $Y_T$ consist of continuous real functions with the same periodicity. Use $\|u\|_{C^2}=\|u\|_\infty+\|u'\|_\infty+\|u''\|_\infty$ on $X_T$ and the supremum norm on $Y_T$, taking suprema over one period. The pendulum forcing map $F_T:X_T\to Y_T$ assigns to an angle $u$ the forcing

$$
F_T(u)(t)=u''(t)+\sin(u(t)).
$$

## Depends on

- [Continuous differentiability on a set](../../smooth-maps/continuous-differentiability-on-a-set.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md)
- [Extended supremum norm on a set](../../../sequences-and-series/convergence/sequences-and-series-of-functions/normal-convergence-of-series-of-functions/sup-norm-on.md): the norms on $X_T$ and $Y_T$ are suprema over one period.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=21), World Scientific, §13.4, Example 13.21, pp. 397–398, (13.31), the two periodic spaces and the map giving the forcing.
- Hunter and Nachtergaele, [*Applied Analysis*, Chapter 5](https://www.math.ucdavis.edu/~hunter/book/ch5.pdf#page=3), §5.1, Examples 5.3–5.4, p. 92, for the norm conventions on one compact interval.
- Mathlib: [Periodic function](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Periodic.lean#L43 "Function.Periodic"): $T$ is a period, not necessarily the least one.
- Mathlib: [Real sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L73 "Real.sin"): applied pointwise to the real angle.
