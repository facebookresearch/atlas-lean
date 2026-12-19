# Sawtooth mode of the explicit heat scheme on the infinite grid

Let $h > 0$ and $k > 0$, and let $\sigma = k/h^2$ be the mesh ratio. The explicit (Euler, forward-time central-space) scheme for the heat equation $u_t = u_{xx}$ on the infinite grid $\{jh : j \in \mathbb{Z}\}$ is

$$v^{n+1}_j = v^n_j + \sigma\bigl(v^n_{j+1} - 2v^n_j + v^n_{j-1}\bigr) \qquad (j \in \mathbb{Z},\ n \ge 0).$$

Started from the sawtooth $v^0_j = (-1)^j$, it gives

$$v^n_j = (1 - 4\sigma)^n\,(-1)^j \qquad (j \in \mathbb{Z},\ n \ge 0),$$

with $0^0 = 1$, so that $\sup_{j} |v^n_j| = |1 - 4\sigma|^n$ for every $n \ge 0$.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Inserting the trial solution $v^n_j = g^n e^{i\xi jh}$ in the scheme gives its amplification factor $g(\xi) = 1 - 4\sigma\sin^2(\xi h/2)$ (Section 3.5, p. 136, and Example 3.5.3, (3.5.10)–(3.5.11), p. 137). As $\xi$ ranges over $[-\pi/h, \pi/h]$, $g(\xi)$ fills the interval $[1 - 4\sigma, 1]$, and for fixed $\sigma$ the scheme is stable in $\ell^2_h$ if and only if $\sigma \le \frac12$ (Section 4.4, Example 4.4.3, (4.4.10), p. 167).

## Related topics

- [Nyquist-mode instability counterexample for periodic 1D FTCS at r = 3/4](ftcs-heat-nyquist-instability-counterexample.md): the same mode on a periodic grid with an even number of points.
- [Exact Fourier amplification factor and L²/L∞ stability of periodic 1D FTCS](ftcs-heat-fourier-amplification-and-stability.md): the amplification factor on the periodic grid.
- [The alternating mode is amplified outside the stability regime](../../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/time-stepping/numerical-time-stepping-for-odes-and-diffusion/alt-mode-amplification-gt-one.md): the periodic alternating mode and the factor $1 - 4r$.
- [Von Neumann stability criterion](von-neumann-stability-criterion.md)
- [Maximum principle for linear schemes with nonnegative weights](linear-schemes-with-nonnegative-weights-summing-to-one.md): for $0 < \sigma \le \frac12$ the coefficients $(\sigma, 1 - 2\sigma, \sigma)$ are nonnegative and sum to $1$.

## Sources

- L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential Equations*, unpublished text, 1996, available from the author's web page, Section 3.5, p. 136 (the amplification factor is found by inserting the trial solution $v^n_j = g^n e^{i\xi jh}$ in the formula) and Example 3.5.3, (3.5.10)–(3.5.11), p. 137 (the Euler formula for $u_t = u_{xx}$ with $\sigma = k/h^2$ has $g(\xi) = 1 - 4\sigma\sin^2(\xi h/2)$); the statement is this trial solution at $\xi = \pi/h$, where $e^{i\xi jh} = (-1)^j$ and $g(\pi/h) = 1 - 4\sigma$. Section 4.4, Example 4.4.3, (4.4.10), p. 167 (as $\xi$ ranges over $[-\pi/h, \pi/h]$, $g(\xi)$ fills the interval $[1 - 4k/h^2, 1]$, and for fixed $\sigma$ the Euler formula is stable if and only if $\sigma \le \frac12$). <https://people.maths.ox.ac.uk/trefethen/pdetext.html>
