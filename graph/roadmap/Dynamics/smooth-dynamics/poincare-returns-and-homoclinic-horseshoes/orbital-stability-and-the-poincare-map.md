# Orbital stability and the Poincaré map

A periodic orbit is stable, or asymptotically stable, exactly when the corresponding fixed point of a Poincaré map on a transversal section is.

Let $M\subseteq\mathbb R^n$ be open, let $f:M\to\mathbb R^n$ be $C^k$ with $k\ge1$, and write $\Phi(t,y)$ for the value at time $t$ of the maximal solution of $\dot x=f(x)$ with $x(0)=y$. Let $x_0\in M$ lie on a nonconstant periodic solution of minimal period $T>0$, with orbit $\gamma(x_0)=\{\Phi(t,x_0):0\le t\le T\}$. Let $\Sigma=\{x\in W:S(x)=0\}$, where $W\subseteq M$ is open and $S:W\to\mathbb R$ is $C^k$ with $DS(x)f(x)\ne0$ for every $x\in\Sigma$, be a hypersurface transversal to $f$ that contains $x_0$. By the return-time lemma there are an open neighbourhood $V$ of $x_0$ and a $C^k$ function $\tau:V\to\mathbb R$ with $\tau(x_0)=T$ and $\Phi(\tau(y),y)\in\Sigma$ for $y\in V$; the Poincaré map is

$$
P_\Sigma:V\cap\Sigma\to\Sigma,\qquad P_\Sigma(y)=\Phi(\tau(y),y),
$$

and $x_0$ is a fixed point of $P_\Sigma$. Call $x_0$ a stable fixed point of $P_\Sigma$ if for every neighbourhood $\widetilde U$ of $x_0$ in $\Sigma$ there is a neighbourhood $\widetilde V\subseteq\widetilde U$ of $x_0$ in $\Sigma$ such that, for every $y\in\widetilde V$, all iterates $P_\Sigma^j(y)$, $j\ge0$, are defined and lie in $\widetilde U$; call it asymptotically stable if moreover there is a neighbourhood $\widetilde W$ of $x_0$ in $\Sigma$ with $P_\Sigma^j(y)\to x_0$ as $j\to\infty$ for every $y\in\widetilde W$. Then:

1. the orbit $\gamma(x_0)$ is stable if and only if $x_0$ is a stable fixed point of $P_\Sigma$;
2. the orbit $\gamma(x_0)$ is asymptotically stable if and only if $x_0$ is an asymptotically stable fixed point of $P_\Sigma$.

Here stability of the orbit is stability as a set: solutions starting near $\gamma(x_0)$ stay near the whole orbit, with no comparison of time parametrizations.

## Depends on

- [Return time to a transversal hypersurface](../period-functions-and-limit-cycles-of-planar-syst/melnikov-integrals-for-periodic-orbits/return-time-to-a-transversal-hypersurface.md)
- [Is Periodic Orbit](../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/is-periodic-orbit.md)
- [Stability of a periodic orbit as a set](../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/linearized-stability-along-periodic-orbits/stability-of-a-periodic-orbit-as-a-set.md)
- [Asymptotic stability of a periodic orbit](../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/linearized-stability-along-periodic-orbits/asymptotic-stability-of-a-periodic-orbit.md)

## Proof depends on

- [Return time to a transversal hypersurface](../period-functions-and-limit-cycles-of-planar-syst/melnikov-integrals-for-periodic-orbits/return-time-to-a-transversal-hypersurface.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=328), AMS Graduate Studies in Mathematics 140, author's preliminary version, §12.2, p. 317, (12.9) and Lemma 12.2 with its proof; stability and asymptotic stability of an orbit, §12.1, p. 315, (12.1); the Poincaré map and the return-time lemma, §6.4, p. 197, (6.23)–(6.25) and Lemma 6.9; stability of fixed points of maps, §10.2, p. 284.
