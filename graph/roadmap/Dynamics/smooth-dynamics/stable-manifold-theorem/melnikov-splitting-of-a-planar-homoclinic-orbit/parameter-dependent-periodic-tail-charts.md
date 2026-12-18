# Parameter-dependent charts for the two local fibers of the continued periodic orbit

Let $U\subseteq\mathbb R^2$ be open, let $\mathbb T=\mathbb R/(2\pi\mathbb Z)$, and let $\eta>0$. Let $f:U\to\mathbb R^2$ and $g:U\times\mathbb T\times(-\eta,\eta)\to\mathbb R^2$ be smooth. Suppose $f(p)=0$ for some $p\in U$ and $Df(p)$ has one negative and one positive eigenvalue. Consider $\dot x=f(x)+\varepsilon g(x,\tau,\varepsilon)$, $\dot\tau=1$, and write $X_\varepsilon(t;x,\tau)$ for the planar flow coordinate at elapsed time $t$ from $(x,\tau)$. There exist $0<\delta<\eta$ and a smooth map $(\tau,\varepsilon)\mapsto p_\varepsilon(\tau)$ from $\mathbb T\times(-\delta,\delta)$ to $U$ such that $p_0(\tau)=p$ and $\{(p_\varepsilon(\tau),\tau):\tau\in\mathbb T\}$ is a periodic orbit for each $|\varepsilon|<\delta$. The derivative $D_xX_\varepsilon(2\pi;p_\varepsilon(0),0)$ has real eigenlines $E^+_\varepsilon$ and $E^-_\varepsilon$ with eigenvalues of modulus less than $1$ and greater than $1$, respectively. Let $P^\pm_\varepsilon$ project onto $E^\pm_\varepsilon$ along the other line. For $\theta\in[0,2\pi]$, set $L_\varepsilon(\theta)=D_xX_\varepsilon(\theta;p_\varepsilon(0),0)$ and $a_\varepsilon(\theta)=L_\varepsilon(\theta)P^\pm_\varepsilon a$ for $a\in E^\pm_0$. There is $r>0$ such that the maps

$$(\theta,a)\longmapsto\bigl(p_\varepsilon(\theta\bmod 2\pi)+a_\varepsilon(\theta)+H^\pm(\theta,a,\varepsilon),\ \theta\bmod 2\pi\bigr),\qquad a\in E^\pm_0,\quad \|a\|<r,$$

parametrize the stable and unstable local branches, respectively. At each phase the image agrees near the orbit point with the corresponding exponential fiber restricted to trajectories that stay in a sufficiently small neighborhood of the orbit for all forward times for $+$ and all backward times for $-$. The correction $H^\pm$ lies in $L_\varepsilon(\theta)E^\mp_\varepsilon$, vanishes at $a=0$, and is jointly $C^1$ on $[0,2\pi]\times\{a\in E^\pm_0:\|a\|<r\}\times(-\delta,\delta)$, with differentiability at the phase endpoints understood by extension to an open interval containing $[0,2\pi]$. The phase lift is used locally, not as a single injective chart across the identified endpoints.

## Depends on

- [Phase-matched exponential fibers of a periodic orbit](phase-matched-exponential-fibers.md)
- [Is Saddle](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-saddle.md)
- [Maximal MFlow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md)
- [Is Periodic Orbit](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Continuation of the lifted periodic orbit of a planar saddle](continued-periodic-orbit-at-a-saddle.md)
- [Local graphs for the stable and unstable fibers of a periodic orbit](local-graphs-for-periodic-fibers.md)

## Sources

- Gerald Teschl, Ordinary Differential Equations and Dynamical Systems, AMS Graduate Studies in Mathematics 140 (2012), author-hosted April 2012 preliminary version, §12.3, Theorem 12.10 and (12.26), p. 321; parameter-dependence argument in §9.2, Theorem 9.6 and (9.29), p. 260.
