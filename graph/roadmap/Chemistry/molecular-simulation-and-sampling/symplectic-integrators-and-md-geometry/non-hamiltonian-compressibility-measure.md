# Invariant Measure of Non-Hamiltonian Flows via Phase-Space Compressibility

If the phase-space compressibility of a flow is the time derivative of a function $w$ along trajectories, then the measure $e^{-w(x)}\,dx$ is invariant; weighted by any function of conserved quantities, it gives the ensemble of extended-system thermostats and barostats.

Let $f:\mathbb{R}^n\to\mathbb{R}^n$ be $C^1$ with a globally defined flow $\varphi_t$ of $\dot x=f(x)$, and let $\kappa=\operatorname{div}f$ be its compressibility. Assume there is a $C^1$ function $w:\mathbb{R}^n\to\mathbb{R}$ with

$$
\nabla w(x)\cdot f(x)=\kappa(x)\qquad\text{for all }x\in\mathbb{R}^n,
$$

that is, $\frac{d}{dt}w(\varphi_t(x))=\kappa(\varphi_t(x))$. Let $\Lambda_1,\dots,\Lambda_r$ be $C^1$ conserved quantities, $\Lambda_i\circ\varphi_t=\Lambda_i$, and $G:\mathbb{R}^r\to[0,\infty)$ Borel.

Theorem. For every $t\in\mathbb{R}$ the Jacobian determinant satisfies $\det D\varphi_t(x)=e^{w(\varphi_t(x))-w(x)}$, and the measure $m(dx)=G(\Lambda(x))\,e^{-w(x)}\,dx$ is invariant: for every Borel $F:\mathbb{R}^n\to[0,\infty]$,

$$
\int_{\mathbb{R}^n}F(\varphi_t(x))\,G(\Lambda(x))\,e^{-w(x)}\,dx=\int_{\mathbb{R}^n}F(x)\,G(\Lambda(x))\,e^{-w(x)}\,dx .
$$

Equivalently $\operatorname{div}\bigl(e^{-w}f\bigr)=0$, the generalized Liouville equation for the density $e^{-w}$.

## Context

This principle determines which statistical ensemble a non-Hamiltonian molecular dynamics scheme samples: for the Nosé-Hoover thermostat, combining the metric factor $e^{-w}$ with the conserved extended energy yields the canonical distribution of the physical variables under an ergodicity assumption.

## Depends on

None.

## Proof depends on

None.

## Expansion

Liouville's formula gives $\partial_t\det D\varphi_t(x)=\kappa(\varphi_t(x))\det D\varphi_t(x)$ with value $1$ at $t=0$, and integrating the hypothesis along the orbit gives $w(\varphi_t(x))-w(x)=\int_0^t\kappa(\varphi_s(x))\,ds$, which yields the Jacobian formula. The change of variables $y=\varphi_t(x)$ then turns $e^{-w(x)}\,dx$ into $e^{-w(y)}\,dy$, while $G(\Lambda(x))=G(\Lambda(y))$ by conservation. The divergence identity follows from the product rule $\operatorname{div}(e^{-w}f)=e^{-w}(\kappa-\nabla w\cdot f)$. Needed prerequisites are Liouville's formula for the variational equation, the change-of-variables theorem for $C^1$ diffeomorphisms, and, for the delta-function form $\prod_i\delta(\Lambda_i-c_i)e^{-w}dx$ on regular level sets, the coarea formula.

## Sources

- M. E. Tuckerman, Y. Liu, G. Ciccotti, G. J. Martyna, Non-Hamiltonian molecular dynamics: Generalizing Hamiltonian phase space principles to non-Hamiltonian systems, J. Chem. Phys. 115 (2001) 1678-1702. [doi:10.1063/1.1378321](https://doi.org/10.1063/1.1378321)
