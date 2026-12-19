# Flux-limited glioma system: invariant unit box

This page is about the flux-limited macroscopic PDE-ODE system for glioma density, normal tissue, acidity and endothelial cells, derived from receptor binding and cell velocity dynamics. It asks whether classical solutions keep all four components within their nondimensionalized range $[0,1]$.

**Macroscopic system.** A multiscale derivation (single-cell receptor binding, a kinetic transport equation for glioma cells with velocity and receptor-occupancy variables, then a Hilbert expansion under hyperbolic scaling) leads, for the glioma density $M$, normal tissue $Q$, acidity (proton concentration) $h$ and endothelial cells $e$, all nondimensionalized to $[0,1]$, to

$$
\begin{aligned}
\partial_t M + \nabla\cdot\big(g(y^*)\,M\big) &= \eta(h, s^*)\,\big(y^* - (y^*)^2\big)\,M(1 - M),\\
\partial_t Q &= c_1 Q(1 - Q - M) - c_2\,\frac{h}{1 + h}\,Q,\\
\partial_t h &= D_h \Delta h + \gamma(1 - h)\,\frac{M}{1 + M} - \delta h e,\\
\partial_t e &= D_e \Delta e - \varsigma_e \nabla\cdot\big(e(1 - e)\nabla h\big) + G_e(h, M)\,e(1 - e),
\end{aligned}
$$

where $y^* = \kappa Q/(\kappa Q + 1)$ is the equilibrium fraction of cell receptors bound to tissue fibers. Here $\kappa > 0$ is the constant of the nondimensionalized receptor binding dynamics $\dot y \propto \kappa(1 - y)Q - y$. The glioma velocity field is

$$
g(y^*) = \frac{a_1}{a_2 s_{\max}}(1 - M)\,\mathbb{D}_W\, b(y^*), \qquad b(y^*) = (1 - \rho_1 - \rho_2)\frac{-\nabla h}{\sqrt{1 + |\nabla h|^2}} + \rho_1 (1 - y^*)\frac{\nabla Q}{\sqrt{1 + |\nabla Q|^2}} + \rho_2 \frac{-\nabla M}{\sqrt{1 + |\nabla M|^2}},
$$

with $\mathbb{D}_W$ the (symmetric positive semidefinite) water diffusion tensor from diffusion tensor imaging, $\rho_1, \rho_2 \ge 0$, $\rho_1 + \rho_2 \le 1$. The constants $a_1, a_2 > 0$ scale cell acceleration and deceleration. $s_{\max} = a_1\alpha_{\max}/a_2$ is the maximal cell speed, with $\alpha_{\max}$ the largest eigenvalue of $\mathbb{D}_W$. $\nabla$ and $\Delta$ are the spatial gradient and Laplacian. The proliferation and vascular growth coefficients are

$$
\eta(h, s^*) = \frac{1 - s^*}{1 + h}, \qquad G_e(h, M) = \nu_e\,\frac{hM}{1 + hM},
$$

where $s^* = |v^*|$ is the speed, in units of the maximal speed $s_{\max}$, of the quasi-stationary velocity $v^* = \frac{a_1}{a_2 s_{\max}}(1 - M)\,\mathbb{D}_W b$ of the cell velocity dynamics. The rate constants are positive: $c_1, c_2, D_h, D_e, \gamma, \delta, \varsigma_e, \nu_e > 0$. All fluxes vanish on the boundary of a bounded smooth domain $\Omega$ (no-flux conditions): $g(y^*)M\cdot\nu = 0$, $D_h\nabla h\cdot\nu = 0$ and $D_e\nabla e\cdot\nu = 0$ on $\partial\Omega$ for $t > 0$, with $\nu$ the outer unit normal. A classical solution on $(0,T)\times\Omega$, $T > 0$, is one with $(M, Q, h, e) \in \big(C^{1,2}((0,T)\times\Omega)\big)^4$.

**Lemma (invariant unit box).** Every classical solution $(M, Q, h, e)$ of the macroscopic system with no-flux boundary conditions and initial data in $[0,1]^4$ satisfies $0 \le M, Q, h, e \le 1$ for all $(t,x) \in (0,T)\times\Omega$.

## Expansion

The density-dependent factor $(1 - M)$ in the velocity (volume filling) and the factor $e(1 - e)$ in the haptotactic flux make the diffusion and taxis coefficients degenerate exactly at the upper bound $1$, so the ordinary parabolic maximum principle does not apply directly. The degenerate comparison principle handles this. Applying it with $u = 1$ to $M$ and $e$, using the logistic structure of their sources, and applying the standard scalar maximum principle to the reaction-diffusion equation for $h$ and to the ODE for $Q$, gives the invariant box. The glioma flux combines flux-limited self-diffusion, repellent pH-taxis and haptotaxis: each gradient enters through $\nabla\phi/\sqrt{1 + |\nabla\phi|^2}$, so the transport speed stays bounded however steep the gradients are. The flux limitation reflects that cells cannot move faster than the maximal speed $s_{\max} = a_1\alpha_{\max}/a_2$. Linear diffusion, by contrast, propagates at infinite speed.

## Depends on

None.

## Proof depends on

- [Degenerate parabolic comparison principle](degenerate-parabolic-comparison-principle.md)

## Sources

- Anne Dietrich, Niklas Kolbe, Nikolaos Sfakianakis and Christina Surulescu, "Multiscale modeling of glioma invasion: from receptor binding to flux-limited macroscopic PDEs", arXiv (2020), Lemma 1.4 (subsection "Invariant sets of regular solution components"), <https://doi.org/10.48550/arXiv.2010.03277>.
