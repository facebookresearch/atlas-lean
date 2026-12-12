# Levinson's Theorem

For a central potential with finite first and second radial moments, the zero-energy value of each partial-wave phase shift equals $\pi$ times the number of bound states in that partial wave, with an extra $\pi/2$ for an s-wave zero-energy resonance.

Work in units with $\hbar^2/(2m)=1$. Let $V:(0,\infty)\to\mathbb{R}$ be measurable with

$$
\int_0^\infty r\,|V(r)|\,dr<\infty, \qquad \int_0^\infty r^2\,|V(r)|\,dr<\infty .
$$

For an integer $l\ge0$ and $k>0$ let $u_l(k,r)$ be the solution of

$$
-u''+\left(\frac{l(l+1)}{r^2}+V(r)\right)u=k^2u
$$

with $u_l(k,r)\sim r^{l+1}$ as $r\to0$, and define the phase shift $\delta_l(k)$ by $u_l(k,r)\propto\sin(kr-l\pi/2+\delta_l(k))+o(1)$ as $r\to\infty$, chosen continuous in $k\in(0,\infty)$ and normalized by $\lim_{k\to\infty}\delta_l(k)=0$. Let $n_l$ be the number of linearly independent square-integrable solutions with angular momentum $l$ and energy at most $0$, that is, bound states, including for $l\ge1$ a possible bound state at energy zero. Say that the s wave has a zero-energy resonance (half-bound state) if the zero-energy equation for $l=0$ has a bounded, not square-integrable, solution regular at the origin. Then the limit $\delta_l(0)=\lim_{k\to0^+}\delta_l(k)$ exists and

$$
\delta_l(0)=\pi n_l \quad\text{for } l\ge1, \qquad \delta_0(0)=\begin{cases}\pi n_0, & \text{no zero-energy resonance},\\ \pi\left(n_0+\tfrac12\right), & \text{zero-energy resonance}.\end{cases}
$$

## Context

Levinson's theorem ties a scattering observable to the bound-state count, giving a topological check on computed phase shifts and on the number of vibrational levels supported by a diatomic interaction potential.

## Depends on

None.

## Proof depends on

None.

## Expansion

Introduce the Jost solution $f_l(k,r)\sim e^{ikr}$ and the Jost function $F_l(k)$, the Wronskian of $f_l(k,\cdot)$ with the regular solution; the moment conditions make $F_l$ analytic in the open upper half plane and continuous up to the real axis, with $F_l(k)\to1$ at infinity and $\delta_l(k)=-\arg F_l(k)$ for real $k>0$. The zeros of $F_l$ in the upper half plane are simple and lie at $i\kappa_n$ with $-\kappa_n^2$ the bound-state energies. Applying the argument principle to a large upper semicircle indented at the origin, using $F_l(-k)=\overline{F_l(k)}$ on the real axis, counts these zeros as the total phase change. The indentation contributes zero, or half a residue when $F_0(0)=0$ with a simple zero, which is the half-bound state. Prerequisites are existence and analyticity of Jost solutions under the moment conditions, the low-energy behavior of $F_l$ at $k=0$, and the argument principle for functions continuous up to the boundary.

## Sources

- Z.-Q. Ma, The Levinson theorem, J. Phys. A: Math. Gen. 39, R625-R659 (2006): [doi:10.1088/0305-4470/39/48/R01](https://doi.org/10.1088/0305-4470/39/48/R01)
- R. G. Newton, Scattering Theory of Waves and Particles, 2nd ed., Springer (1982), Sec. 12.1: [doi:10.1007/978-3-642-88128-2](https://doi.org/10.1007/978-3-642-88128-2)
