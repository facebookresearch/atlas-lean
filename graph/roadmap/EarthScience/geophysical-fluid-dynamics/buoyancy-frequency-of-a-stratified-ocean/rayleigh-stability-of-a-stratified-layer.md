# Rayleigh's stability criterion for a stratified layer at rest

Consider an inviscid incompressible fluid at rest in the slab $0<z<L$, unbounded horizontally, between rigid impermeable planes. Height $z$ increases upwards, gravity acts downwards with acceleration $g>0$, and $L>0$. The equilibrium density $\sigma\in C^1([0,L];\mathbb R)$ is strictly positive. Each particle retains its density.

Fix a horizontal wavenumber $k>0$ and take the horizontal coordinate $x$ along the wavevector. In the linearised problem, a vertical velocity mode has the form $w(z)e^{i(kx+nt)}$, where $t$ is time, $i^2=-1$ and $n\in\mathbb C\setminus\{0\}$. Its amplitude $w\in C^2([0,L];\mathbb C)$ is not identically zero and satisfies

$$
(\sigma w')'-k^2\left(\sigma+\frac{g\sigma'}{n^2}\right)w=0\quad (0<z<L),
\qquad w(0)=w(L)=0,
$$

where primes denote height derivatives. Call $n^2$ admissible if such an amplitude exists.

Every admissible $n^2$ is real. If $\sigma'<0$ throughout the layer, all admissible values are positive (oscillations). If $\sigma'>0$ throughout, all are negative. Even if the gradient changes sign, $\sigma'(z_0)>0$ at any one interior height $z_0$ suffices for at least one negative admissible value. Such a value gives a growing mode with $\operatorname{Im}n<0$.

## Depends on

None.

## Proof depends on

- [A smooth compactly supported cutoff](../../../Analysis/calculus-in-normed-spaces/smooth-maps/bumps-supported-in-a-prescribed-neighbourhood/a-smooth-compactly-supported-cutoff.md) — take the cutoff to equal $1$ at $z_0$ with support inside a neighbourhood of $z_0$ in $(0,L)$ where $\sigma'>0$.
- [Completeness of Sobolev spaces on open domains](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md)
- [Dirichlet compactness on a domain of finite volume](../../../Analysis/function-spaces/rellich-kondrachov-theorem/dirichlet-compactness-on-a-domain-of-finite-volume.md)
- [Minimisation on a weakly closed bounded set](../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/minimum-on-a-weakly-closed-bounded-set.md)
- [Nikodym’s characterization by absolute continuity on coordinate lines](../../../MeasureTheory/real-functions/absolutely-continuous-functions/sobolev-functions-on-coordinate-lines/nikodym-characterization-on-coordinate-lines.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Zero derivative traces and compactly supported approximation](../../../Analysis/function-spaces/sobolev-embedding-theorem/endpoint-traces-of-interval-sobolev-derivatives/zero-derivative-traces-and-compactly-supported-approximation.md)

## Sources

- Lord Rayleigh, [*Scientific Papers*, vol. II](https://archive.org/details/cu31924005544139), Cambridge University Press, 1900, art. 100 (1883), pp. 200–201, (1)–(10) for the linearisation and mode equation; p. 202, (14)–(17), and p. 203, first paragraph, for reality, signs and the variational instability criterion. We take the finite endpoints of (14) to be the walls of (22)–(23), p. 203, use $k$ for the horizontal wavenumber magnitude and make the classical differentiability assumptions explicit.
