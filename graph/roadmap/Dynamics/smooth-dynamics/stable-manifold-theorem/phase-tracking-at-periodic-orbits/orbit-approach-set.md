# Points whose trajectory approaches an orbit

Let $U$ be an open subset of $\mathbb R^n$ and let $f:U\to\mathbb R^n$ be any vector field on it. A pair $(t,x)\in\mathbb R\times U$ lies in the [flow domain](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow-domain.md) if some solution $\gamma$ of $\gamma'=f(\gamma)$ with $\gamma(0)=x$ exists on an open interval containing $0$ and $t$. The [maximal flow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md) $\Phi$ takes the value $\Phi(t,x)=\gamma(t)$ for one such solution $\gamma$, chosen for each pair $(t,x)$ in the flow domain, and $\Phi(t,x)=x$ outside it. Without uniqueness of solutions the values $\Phi(t,x)$ for different $t$ need not lie on one trajectory. Let $x_0\in U$ and put $q(t)=\Phi(t,x_0)$ for $t\in\mathbb R$.

Let $\Gamma=\{q(t):t\in\mathbb R\}$. For $\sigma=+1$ (forward) or $\sigma=-1$ (backward), the set $W^\sigma(\Gamma)$ consists of the points $x\in U$ for which every time $t$ with $\sigma t\ge0$ gives a pair $(t,x)$ in the flow domain and the distance to $\Gamma$ tends to zero:

$$\inf_{z\in\Gamma}\|\Phi(t,x)-z\|\to0\qquad\text{as }\sigma t\to+\infty.$$

The definition picks neither a phase nor an exponential rate. The intended case is a $C^1$ field with $q$ a nonconstant periodic solution; the definition requires neither.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=331), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §12.3, pp. 320–321, (12.16)–(12.17), (12.21) and (12.23)–(12.24).
