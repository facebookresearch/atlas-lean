# Weak Lagrangian solution of the physical semigeostrophic equations

Let $\Omega\subset\mathbb R^3$ be bounded and open, $T>0$, $1\le r<\infty$, and $P_0\in W^{1,\infty}(\Omega)$ convex. Write $\lambda_\Omega=\mathcal L^3|_\Omega$ and $J(a_1,a_2,a_3)=(-a_2,a_1,0)$. Here $W^{1,s}$ means that the function and its first weak derivatives are in $L^s$.

A weak Lagrangian solution with these data consists of a pressure $P$ and a Borel particle map $F:[0,T)\times\Omega\to\Omega$ satisfying the following conditions. Write $P_t=P(t,\cdot)$ and $F_t=F(t,\cdot)$.

- $P_t$ is convex for each time, $P\in L^\infty(0,T;W^{1,\infty}(\Omega))\cap C([0,T);W^{1,r}(\Omega))$ and $F\in C([0,T);L^r(\Omega;\mathbb R^3))$.
- $P(0,\cdot)=P_0$ and $F_0=\mathrm{id}$ almost everywhere.
- For every $0<t<T$, $(F_t)_\#\lambda_\Omega=\lambda_\Omega$. There is a Borel map $G:[0,T)\times\Omega\to\Omega$ such that, for each such $t$, $G_t$ also preserves $\lambda_\Omega$ and both $F_t\circ G_t$ and $G_t\circ F_t$ equal the identity almost everywhere.
- With $Z(t,x)=\nabla P_t(F_t(x))$, for each $\varphi\in C_c^1([0,T)\times\Omega;\mathbb R^3)$ one has

    $$
    \int_0^T\!\int_\Omega
      \big[Z\cdot\partial_t\varphi+J(Z-F)\cdot\varphi\big]\,dx\,dt
    +\int_\Omega\nabla P_0(x)\cdot\varphi(0,x)\,dx=0.
    $$

## Depends on

- [Modified pressure and the physical system](semigeostrophic-physical-system.md)
- [Pushforward of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md)
- [Sobolev class on an open set](../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Time-integrable Sobolev classes](../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-lq-sobolev.md)

## Proof depends on

None.

## Sources

- M. Cullen and M. Feldman, [*Lagrangian solutions of semigeostrophic equations in physical space*](https://people.math.wisc.edu/~mfeldman2/lpubl/cullen-feldman.pdf), SIAM J. Math. Anal. 37 (2006), 1371–1395, author's copy of 20 April 2005, Definition 2.4(i)–(iv), pp. 6–7, (2.33)–(2.38).
