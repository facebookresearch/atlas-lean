# Nonlinear Rossby adjustment under space-time filtering

Take the periodic [rotating shallow-water system](f-plane-and-beta-plane-shallow-water-equations.md) on $\mathbb T^2=(\mathbb R/2\pi\mathbb Z)^2$ in the scaling $F=1$ of Majda and Embid: the Rossby number, Froude number and ratio of perturbation height scale to mean depth all equal $\varepsilon>0$. Write $z=(x,y)$ for position, $t$ for advective time, $v^\perp=(-v_2,v_1)$ for a horizontal velocity $v=(v_1,v_2)$, and $h$ for the dimensionless height perturbation.

Let $U^\varepsilon=(v,h)$ solve

$$
\begin{aligned}
\partial_t v+(v\cdot\nabla)v+\varepsilon^{-1}(v^\perp+\nabla h)&=0,\\
\partial_t h+\nabla\cdot(hv)+\varepsilon^{-1}\nabla\cdot v&=0
\end{aligned}
$$

with fixed smooth data $U_0:\mathbb T^2\to\mathbb R^3$ at $t=0$, not necessarily balanced. Fix $T>0$. Assume that for all sufficiently small $\varepsilon>0$ these solutions are smooth on $[0,T]$ and that the fast-wave approximation holds there. Specifically, assume a smooth solution $A$ of the [averaged equation](resonant-shallow-water-triads.md) with $A(0)=U_0$, independent of $\varepsilon$, such that

$$
\lim_{\varepsilon\downarrow0}
\big\|U^\varepsilon-e^{-(t/\varepsilon)L}A\big\|_{L^2(\mathbb T^2\times[0,T])}=0.
$$

Here $L$ is the [fast operator](periodic-shallow-water-normal-modes.md) at $F=1$. The common interval and the indicated norm control of the remainder are hypotheses, not conclusions of this filtering statement.

Set $U_g=P_0A$, so $U_g(0)=P_0U_0$. Assume explicitly that this slow projection has the quasigeostrophic form $U_g=(\nabla^\perp\psi,\psi)$ on $[0,T]$, where $\nabla^\perp\psi=(-\partial_y\psi,\partial_x\psi)$ and the smooth periodic streamfunction $\psi$ and potential vorticity $q$ satisfy

$$
q=\Delta\psi-\psi,\qquad \partial_t q+\nabla^\perp\psi\cdot\nabla q=0.
$$

Then for each fixed smooth filter $\phi:\mathbb T^2\times[0,T]\to\mathbb R^3$,

$$
\lim_{\varepsilon\downarrow0}\int_0^T\int_{\mathbb T^2}\phi(z,t)\cdot U^\varepsilon(z,t)\,dz\,dt
=\int_0^T\int_{\mathbb T^2}\phi(z,t)\cdot U_g(z,t)\,dz\,dt.
$$

## Depends on

- [Rotating shallow water on the f-plane](f-plane-and-beta-plane-shallow-water-equations.md)
- [Slow and fast modes of periodic rotating shallow water](periodic-shallow-water-normal-modes.md)
- [The averaged shallow-water equation](resonant-shallow-water-triads.md)
- [Single-layer potential vorticity](../quasigeostrophic-energy-and-enstrophy/potential-vorticity.md)
- [Potential-vorticity transport residual](../quasigeostrophic-energy-and-enstrophy/transport-residual.md)

## Proof depends on

- [Cauchy–Schwarz inequality](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md) for pairing the space-time remainder with the filter.
- [Riemann–Lebesgue lemma](../../../Analysis/function-spaces/fourier-sobolev-spaces/riemann-lebesgue-on-euclidean-space.md) for the time integral of each fast mode.
- [Periodic integration by parts](../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/fourier-coeff-on-eq-of-has-deriv-at.md) and the [Fourier coefficient bound](../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/norm-fourier-coeff-on-le-of-bound.md) for a majorant $C(1+|k|^2)^{-2}$ of each filtered mode at wavevector $k\in\mathbb Z^2$, with $C$ independent of $k$, $t$ and $\varepsilon$.
- [Absolute convergence of the binary lattice sum](../../../NumberTheory/modular-forms-q-series/modular-forms/epstein-zeta-kronecker-limit-formulas-eta-function/epstein-zeta-function-of-a-binary-form/positive-definite-form-lattice-sums.md) with form $|k|^2$ and exponent $2$ for summability of the majorant away from $k=0$.
- [Dominated convergence](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md) for summing the filtered modes.

## Sources

- A. J. Majda and P. Embid, [*Averaging over Fast Gravity Waves for Geophysical Flows with Unbalanced Initial Data*](https://math.nyu.edu/inmemoriam/majda/pdfFiles/TheorCompFluidDyn%201998%20Majda%20Embid.pdf), Theoretical and Computational Fluid Dynamics 11 (1998). Section 1, p. 156, discusses periodic data without a balance constraint. In §1.1, pp. 157–159, (3)–(5) and (8)–(11) give the variables and scaled equations for fixed $F>0$. This page sets $F=1$ and takes both periods to be $2\pi$. It uses (13), (15)–(16) and (20), pp. 159–160, as hypotheses: $A$ denotes the averaged profile and $P_0A$ the quasigeostrophic component. The smooth common interval and the space-time $L^2$ interpretation of the remainder are explicit assumptions here; (20) does not specify that norm. The conclusion is the filtering step from (20) and (23) to (24)–(25), pp. 160–161, not a proof of the approximation or of slow-mode decoupling.
