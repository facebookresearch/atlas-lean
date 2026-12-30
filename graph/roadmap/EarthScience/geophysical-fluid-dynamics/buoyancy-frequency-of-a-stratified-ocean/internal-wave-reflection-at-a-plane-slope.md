# Internal-wave reflection at a plane slope

A rigid slope can increase an internal wave's wavenumber and velocity amplitude without changing the inclination of its energy ray. Reversing the ray path gives the opposite effect.

Consider a non-rotating, inviscid Boussinesq fluid at rest with uniform stable stratification. Denote its buoyancy frequency by $N>0$, independent of height. In a vertical section with horizontal coordinate $x$ and height $z$, use the two-dimensional linear model for the streamfunction $\psi$ and velocity $\mathbf u$ at time $t$:

$$
\partial_t^2(\partial_x^2+\partial_z^2)\psi+N^2\partial_x^2\psi=0,
\qquad \mathbf u=(-\partial_z\psi,\partial_x\psi).
$$

The fixed wall passes through the origin at angle $0\leq\alpha\leq\pi/2$ above horizontal. Its tangent is $\boldsymbol\tau=(\cos\alpha,\sin\alpha)$ and the fluid occupies the side into which $\mathbf n=(-\sin\alpha,\cos\alpha)$ points.

Take a plane wave solution

$$
\psi=\operatorname{Re}\!\left(a e^{i(\mathbf k\cdot(x,z)-\omega t)}\right),
\qquad a\in\mathbb C\setminus\{0\},\quad \mathbf k\in\mathbb R^2\setminus\{0\},\quad 0<\omega<N.
$$

Let $\omega$ denote angular frequency, $\mathbf k$ the wavevector, $K=|\mathbf k|$ the wavenumber and $U$ the peak speed of this wave alone. Its ray follows the group velocity $\nabla_{\mathbf k}\omega$ on the positive frequency branch. The incident wave (subscript $i$) has strictly negative ray component along $\mathbf n$. Seek one reflected wave (subscript $r$) of the same class with strictly positive ray component along $\mathbf n$. Require zero total normal velocity at every wall point for all times.

**Reflection law.** Let $\theta=\arcsin(\omega_i/N)$. If $\alpha\ne\theta$, there is exactly one such reflected wave. It satisfies

$$
\omega_r=\omega_i,\qquad \mathbf k_r\cdot\boldsymbol\tau=\mathbf k_i\cdot\boldsymbol\tau.
$$

Both ray lines make angle $\theta$ with the horizontal and $\pi/2-\theta$ with the vertical. Their slopes have opposite signs. Put

$$
F=\frac{\sin(\theta+\alpha)}{|\sin(\theta-\alpha)|}.
$$

Then the two ratios are equal:

$$
\frac{K_r}{K_i}=\frac{U_r}{U_i}=
\begin{cases}
F & \text{if the incident ray line has negative slope},\\
1/F & \text{if it has positive slope}.
\end{cases}
$$

For an inclined wall ($0<\alpha<\pi/2$, $\alpha\ne\theta$), these cases give focusing ($F>1$) and defocusing ($1/F<1$), respectively. A horizontal or vertical wall gives $F=1$.

At the critical inclination $\alpha=\theta$ there is no outgoing plane wave of the specified kind that cancels the incident normal velocity.

## Depends on

- [Buoyancy frequency for linear stratification](brunt-vaisala-from-gradient.md)
- [Group velocity from dispersion](../../../Physics/waves-and-acoustics/superposition-beats-and-group-velocity/group-velocity-of-a-wave-packet.md)

## Proof depends on

- [Cancellation of two plane-wave normal velocities on a line](canceling-two-plane-wave-traces.md)
- [Signed ray branches for internal waves at a slope](signed-ray-branches-at-a-slope.md)
- The identity $\sin^2(\theta+\alpha)-\sin^2(\theta-\alpha)=\sin(2\theta)\sin(2\alpha)$.

## Expansion

Check the source for the dispersion and wall conventions. Substitute the plane wave into the streamfunction equation. Use the nonzero incident normal ray component to rule out zero tangential wavenumber, then match the traces. At fixed signed tangential wavenumber classify the outgoing branch, compare peak speeds and handle critical inclination separately.

## Remarks

The source's claims beyond the statement above. Bratspiess et al. show a beam advancing along a parabolic channel. In the transverse direction it narrows as it nears the critical-slope line on the bed. They report increasing particle speeds and shrinking length scales near this line, where dissipation and nonlinearity become important (§3.2.2, figure 3, pp. A14-7–A14-8).

## Sources

The two-direction formula, uniqueness and the obstruction at criticality are derived here. The references give the model, conventions and examples.

- D. Varma, M. Mathur and T. Dauxois, [*Instabilities in internal gravity waves*](https://www.aimspress.com/aimspress-data/mine/2023/1/PDF/mine-05-01-016.pdf), Mathematics in Engineering 5(1) (2023), §§2.1–2.3.1, pp. 3–5, (2.4)–(2.8) for the linear model, plane waves and ray directions; §4.1.4, p. 15, figure 6 and preceding paragraph for matching at the slope. Here $\theta$ and $\alpha$ denote the figure's $\beta$ and $\gamma$.
- F. Beckebanze, K. M. Grayson, L. R. M. Maas and S. B. Dalziel, [*Experimental evidence of internal wave attractor signatures hidden in large-amplitude multi-frequency wave fields*](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/experimental-evidence-of-internal-wave-attractor-signatures-hidden-in-largeamplitude-multifrequency-wave-fields/08FEC37140FF38C7CA1E626235039D9F), J. Fluid Mech. 915 (2021), A41, §1, p. A41-2, for how focusing and defocusing change scale and amplitude. In their focusing geometry ($\alpha>\theta$), the sine quotient denoted by $\gamma$ is our $F$ (§2, p. A41-4; §3.1, p. A41-9).
- N. Bratspiess, L. Maas and E. Heifetz, [*On internal wave whispering gallery modes in channels and critical-slope wave attractors*](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/on-internal-wave-whispering-gallery-modes-in-channels-and-criticalslope-wave-attractors/68F3E428EEF3302DB014A6E1FC31BB83), J. Fluid Mech. 1032 (2026), A14, §1, p. A14-2, §2, (2.3)–(2.5) and figure 1, pp. A14-3–A14-5, and §3.1, p. A14-5, for the angle and critical-slope conventions; §3.2.2 and figure 3, pp. A14-7–A14-8, for the channel example.
