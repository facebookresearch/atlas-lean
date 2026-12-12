# Herman-Kluk Propagator Error Theorem

The Herman-Kluk frozen-Gaussian initial-value representation approximates the semiclassical Schroedinger propagator in operator norm with error of first order in Planck's constant, uniformly on bounded time intervals, for smooth subquadratic potentials.

Let $d\ge1$, $0<\varepsilon\le1$ play the role of $\hbar$, and let $V\in C^\infty(\mathbb{R}^d;\mathbb{R})$ be subquadratic: $\partial^\alpha V$ is bounded on $\mathbb{R}^d$ for every multi-index with $|\alpha|\ge2$. Let $H=-\tfrac{\varepsilon^2}{2}\Delta+V$ and $h(q,p)=\tfrac12|p|^2+V(q)$, with Hamiltonian flow $\Phi^t(z)=(q_t,p_t)$ for $z=(q,p)\in\mathbb{R}^{2d}$, which is globally defined. For $z\in\mathbb{R}^{2d}$ let

$$
g_z(x)=(\pi\varepsilon)^{-d/4}\exp\Bigl(-\frac{|x-q|^2}{2\varepsilon}+\frac{i\,p\cdot(x-q)}{\varepsilon}\Bigr),
$$

let $S(t,z)=\int_0^t\bigl(p_s\cdot\dot q_s-h(q_s,p_s)\bigr)ds$, and with the monodromy blocks $M_{qq}=\partial q_t/\partial q$, $M_{qp}=\partial q_t/\partial p$, $M_{pq}=\partial p_t/\partial q$, $M_{pp}=\partial p_t/\partial p$ let

$$
R(t,z)=\Bigl[\det\tfrac12\bigl(M_{qq}+M_{pp}-iM_{qp}+iM_{pq}\bigr)\Bigr]^{1/2},
$$

where the matrix inside is invertible for all $(t,z)$ and the square root is the branch continuous in $t$ with $R(0,z)=1$. The Herman-Kluk operator is

$$
\mathcal{I}^\varepsilon(t)\psi=(2\pi\varepsilon)^{-d}\int_{\mathbb{R}^{2d}}R(t,z)\,e^{iS(t,z)/\varepsilon}\,\langle g_z,\psi\rangle\,g_{\Phi^t(z)}\,dz,\qquad \psi\in\mathcal{S}(\mathbb{R}^d),
$$

which extends to a bounded operator on $L^2(\mathbb{R}^d)$. Then for every $T>0$ there exists $C_T$ such that for all $\varepsilon\in(0,1]$

$$
\sup_{|t|\le T}\bigl\|e^{-itH/\varepsilon}-\mathcal{I}^\varepsilon(t)\bigr\|_{L^2\to L^2}\le C_T\,\varepsilon .
$$

Moreover, for every $N\ge1$ there are correction operators $\mathcal{I}^\varepsilon_j(t)$, $1\le j\le N$, of the same frozen-Gaussian form with amplitudes computable from derivatives of the flow, such that $\|e^{-itH/\varepsilon}-\mathcal{I}^\varepsilon(t)-\sum_{j=1}^N\varepsilon^j\mathcal{I}^\varepsilon_j(t)\|=O(\varepsilon^{N+1})$ uniformly for $|t|\le T$.

## Context

The Herman-Kluk propagator is among the most widely used semiclassical initial-value representations in chemical dynamics, since it avoids root searches and caustics of the van Vleck propagator and is used for vibrational spectra, reaction dynamics and nonadiabatic semiclassical simulations.

## Depends on

None.

## Proof depends on

None.

## Expansion

One shows that $\mathcal{I}^\varepsilon(t)$ is a Fourier integral operator with complex phase whose boundedness on $L^2$ follows from a Cotlar-Stein or Bargmann-transform argument using the subquadratic bounds on the flow. Differentiating in $t$ gives $i\varepsilon\partial_t\mathcal{I}^\varepsilon-H\mathcal{I}^\varepsilon$ as a frozen-Gaussian operator whose amplitude vanishes to first order at $x=q_t$; the Herman-Kluk prefactor $R$ is precisely the choice making the order-$\varepsilon^0$ and order-$\varepsilon^{1/2}$ terms cancel after an integration by parts in $z$. Duhamel's formula then yields the $O(\varepsilon)$ bound, and iterating the construction with transport equations for higher amplitudes gives the full expansion. Prerequisites include Bargmann transforms, complex-phase Fourier integral operators with $L^2$ boundedness, global estimates on the Hamiltonian flow for subquadratic potentials, and invertibility of the Herman-Kluk matrix via symplecticity.

## Sources

- [M. F. Herman, E. Kluk, A semiclassical justification for the use of non-spreading wavepackets in dynamics calculations, Chem. Phys. 91, 27-34 (1984)](https://doi.org/10.1016/0301-0104%2884%2980039-7)
- [T. Swart, V. Rousse, A Mathematical Justification for the Herman-Kluk Propagator, Commun. Math. Phys. 286, 725-750 (2009)](https://doi.org/10.1007/s00220-008-0681-4)
