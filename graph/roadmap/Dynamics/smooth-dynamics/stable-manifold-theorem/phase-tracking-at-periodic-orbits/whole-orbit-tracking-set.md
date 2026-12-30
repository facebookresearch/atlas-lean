# Whole-orbit exponential tracking set

Let $U$ be an open subset of $\mathbb R^n$ and let $f:U\to\mathbb R^n$ be any vector field on it. A pair $(t,x)\in\mathbb R\times U$ lies in the [flow domain](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow-domain.md) if some solution $\gamma$ of $\gamma'=f(\gamma)$ with $\gamma(0)=x$ exists on an open interval containing $0$ and $t$. The [maximal flow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md) $\Phi$ takes the value $\Phi(t,x)=\gamma(t)$ for one such solution $\gamma$, chosen for each pair $(t,x)$ in the flow domain, and $\Phi(t,x)=x$ outside it. Without uniqueness of solutions the values $\Phi(t,x)$ for different $t$ need not lie on one trajectory. Let $x_0\in U$ and put $q(t)=\Phi(t,x_0)$ for $t\in\mathbb R$.

For $\sigma=+1$ (forward) or $\sigma=-1$ (backward) and a real cutoff $T$, the whole-orbit set $M^\sigma(x_0,T)$ is the union of the [fixed-phase fibers](fixed-phase-tracking-set.md) $M^\sigma_\theta$ of $x_0$ over the phases in $[0,T)$:

$$M^\sigma(x_0,T)=\bigcup_{0\le\theta<T}M^\sigma_\theta.$$

It depends on the base point $x_0$ and on $T$, and it is empty for $T\le0$. The definition requires neither smoothness nor periodicity. The intended case is a $C^1$ field with $q$ a nonconstant solution of period $T>0$ and orbit $\Gamma=\{q(t):t\in\mathbb R\}$. There the union runs over all phases, and the set is written $M^\sigma(\Gamma)$.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=331), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §12.3, pp. 320–321, (12.16)–(12.17), (12.21) and (12.23)–(12.24).
