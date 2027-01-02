# Fast pairs cancel in the slow vorticity projection

Let $A=(v,h)$ be the averaged solution for $F=1$ on $\mathbb T^2=(\mathbb R/2\pi\mathbb Z)^2$ from
[uniform shallow-water time and convergence after filtering](uniform-shallow-water-time-and-convergence-after-filtering.md),
with fixed real initial data $U_0\in H^s(\mathbb T^2;\mathbb R^3)$ for an integer $s\ge 5$.
Write $P_0$ for the zero-frequency projection of the fast operator $L$ and put

$$
Q(v,h)=\partial_x v_2-\partial_y v_1-h,\qquad q=QA,\qquad
\nabla^\perp\psi=(-\partial_y\psi,\partial_x\psi).
$$

Use $B((v,h),(w,g))=((v\cdot\nabla)w,\nabla\cdot(hw))$ for ordered interactions.
In the averaged quadratic term, the two orders of each pair of fast modes with opposite frequencies
have zero combined contribution to the slow projection, even when the wavevectors sum to a nonzero vector.
On the common interval $[0,T]$ the slow component satisfies

$$
P_0 A=(\nabla^\perp\psi,\psi),\qquad (\Delta-1)\psi=q,
\qquad \partial_t q+\nabla^\perp\psi\cdot\nabla q=0,\qquad q(0)=QU_0.
$$

Here $\Delta=\partial_x^2+\partial_y^2$ and $\psi$ is periodic. Its constant Fourier coefficient is
$\widehat\psi(0)=-\widehat q(0)=\widehat h(0)$. Two such solutions with the same initial slow projection
have the same slow projection throughout their common time interval, regardless of their initial fast amplitudes.

For the potential-vorticity ratio in the unaveraged equations, see
[material conservation of shallow-water potential vorticity](../shallow-water-potential-vorticity/shallow-water-potential-vorticity-conser.md).

## Depends on

- [Uniform shallow-water time and convergence after filtering](uniform-shallow-water-time-and-convergence-after-filtering.md)
- [Slow and fast periodic modes](periodic-shallow-water-normal-modes.md) and [resonant triads](resonant-shallow-water-triads.md)
- [Single-layer potential vorticity](../quasigeostrophic-energy-and-enstrophy/potential-vorticity.md) with $L_d=1$, $\beta=0$, and the [transport residual](../quasigeostrophic-energy-and-enstrophy/transport-residual.md)

## Proof depends on

- [Conservation of the linear potential-vorticity anomaly](../shallow-water-potential-vorticity/linear-pv-anomaly.md) for the fast evolution
- [Fourier product rule](../../../Analysis/harmonic-analysis/fourier-series/finite-fourier-polynomials-on-the-two-dimensiona/derivative-mul.md) for the curl of the advective term
- [Parseval's identity](../../../Analysis/harmonic-analysis/fourier-series/finite-fourier-polynomials-on-the-two-dimensiona/parseval.md) and [Gronwall's inequality](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md) for uniqueness of the slow evolution

## Sources

- A. J. Majda and P. Embid, [*Averaging over Fast Gravity Waves for Geophysical Flows with Unbalanced Initial Data*](https://math.nyu.edu/inmemoriam/majda/pdfFiles/TheorCompFluidDyn%201998%20Majda%20Embid.pdf), Theoretical and Computational Fluid Dynamics 11 (1998), §1.1, pp. 157–159, (8)–(13), p. 160, (20)–(23), and the paragraph after (25), p. 161 (not read; unverified), for the potential-vorticity convention and the slow evolution. The cancellation and transport statement in this setting are derived here.
