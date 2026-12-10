# Normally hyperbolic quasi-steady-state reduction

When is it justified to eliminate the fast variables of a slow-fast physiological model by their quasi-steady states? This page treats the case where the critical manifold of the model is normally hyperbolic. It describes what the slow dynamics of the full model then looks like.

**Setting.** A dimensionless physiological model in slow-fast form

$$v'=f(v,m,n,\mu,\varepsilon),\qquad m'=h(v,m,n,\mu,\varepsilon),\qquad n'=\varepsilon\,g(v,m,n,\mu,\varepsilon),$$

has fast variables $(v,m)\in\mathbb R\times\mathbb R^j$ (voltage or cytosolic calcium $v$, fast gates $m$), slow variables $n\in\mathbb R^l$, parameters $\mu$ and $0<\varepsilon\ll1$. Here $f$, $h$ and $g$ are order-one smooth vector-valued functions, and the prime denotes differentiation with respect to the fast time $t$. Its critical manifold is $S_0=\{f=h=0\}$ at $\varepsilon=0$. This is the $l$-dimensional manifold of equilibria of the layer problem, which is the system at $\varepsilon=0$. The matrix $J=\begin{bmatrix}\partial_vf&D_mf\\\partial_vh&D_mh\end{bmatrix}$ is the layer-problem Jacobian on $S_0$. On the slow time $\tau=\varepsilon t$, an overdot denotes $d/d\tau$. The reduced flow on $S_0$ is $\dot n=g(v,m,n,\mu,0)$, with $(v,m,n)$ constrained to $S_0$. Eliminating $v$ and $m$ by their quasi-steady states means replacing them by values that solve $f=h=0$.

**Proposition (normally hyperbolic case).** If every eigenvalue of $J$ has nonzero real part along $S_0$, there is an $l$-dimensional invariant slow manifold $S_\varepsilon$, a smooth $O(\varepsilon)$ perturbation of $S_0$ given as a graph $(v,m)=(\hat V(n,\mu,\varepsilon),\hat M(n,\mu,\varepsilon))$, and the slow flow $\dot n=g(\hat V,\hat M,n,\mu,\varepsilon)$ on it is a regular $O(\varepsilon)$ perturbation of the reduced flow on $S_0$. If all eigenvalues have negative real part, eliminating $v$ and $m$ by their quasi-steady states is correct to leading order after a transient.

## Depends on

None.

## Proof depends on

None.

## Expansion

This case is Fenichel's persistence theorem.

## Sources

- W. Zhang, V. Kirk, J. Sneyd, M. Wechselberger, "Changes in the criticality of Hopf bifurcations due to certain model reduction techniques in systems with multiple timescales", Journal of Mathematical Neuroscience 1 (2011) 9, Section 2: Assumption 1 and Proposition 1, <https://doi.org/10.1186/2190-8567-1-9>, PMCID PMC3520151.
