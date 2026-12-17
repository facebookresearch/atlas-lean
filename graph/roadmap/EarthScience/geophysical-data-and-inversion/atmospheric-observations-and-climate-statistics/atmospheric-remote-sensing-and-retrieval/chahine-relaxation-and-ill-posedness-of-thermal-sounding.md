# Ill-posedness of Fredholm thermal sounding and Chahine relaxation

Linearized nadir sounding with finitely many channels is a Fredholm map of the first kind with an infinite-dimensional null space, so radiances never fix the temperature profile; Riemann–Lebesgue shows fixed-amplitude oscillations $\epsilon\sin(nz)$ are invisible as $n \to \infty$, and Chahine's relaxation keeps iterates positive.

**Setting.** Use the [nadir weighting functions](nadir-satellite-radiance-weighting-function.md) $W_{\nu}$ of channels $\nu_1, \dots, \nu_m$ ($m \ge 1$), each continuous and integrable on $[0, \infty)$. Fix a continuous reference profile $\bar T(z)$ with values in a compact interval $[T_{\min}, T_{\max}] \subset (0, \infty)$. Linearizing $B_\nu$ in temperature about $\bar T$, for a fixed surface, gives the linear map $L$ from bounded measurable perturbations $h$ to $\mathbb{R}^m$,

$$
(Lh)_i = \int_0^\infty \mathcal{K}_i(z)\,h(z)\,dz, \qquad \mathcal{K}_i(z) = \frac{\partial B_{\nu_i}}{\partial T}\bigl(\bar T(z)\bigr)\,W_{\nu_i}(z), \qquad i = 1, \dots, m .
$$

Since $\partial B_\nu/\partial T$ is continuous and positive on $[T_{\min}, T_{\max}]$, each kernel satisfies $\mathcal{K}_i \in L^1(0, \infty)$ and $\mathcal{K}_i \ge 0$.

**Theorem (nonuniqueness and sensitivity).**

- The null space of $L$ on the space $L^\infty(0, \infty)$ of bounded measurable profiles has infinite dimension, because $L$ maps an infinite-dimensional space into $\mathbb{R}^m$ (its kernel has codimension at most $m$). Hence the radiances never determine the profile, and no inequality $\|h\|_\infty \le C\,\|Lh\|$ with a finite constant $C$ can hold for all bounded $h$.
- For fixed amplitude $\epsilon > 0$, the profiles $h_n(z) = \epsilon\sin(nz)$ satisfy $(Lh_n)_i \to 0$ as $n \to \infty$ for every channel, by the Riemann–Lebesgue lemma, while $\|h_n\|_\infty = \epsilon$ for all $n$ and $\int_a^b h_n(z)^2\,dz \to \epsilon^2 (b - a)/2$ on every layer $[a, b]$.

The second item illustrates how broad, overlapping kernels average away vertical structure finer than their width: the radiance changes caused by such oscillations fall below any fixed noise level once $n$ is large. On any linear complement of the null space the restricted map is a bijection of a space of dimension at most $m$ onto the range, so its inverse there is continuous; the practical difficulty is that the true profile need not lie in a chosen complement, which is why retrievals add prior information. The same nonuniqueness appears in [travel-time tomography](../../null-space-in-travel-time-tomography/travel-time-same-iff-nullspace.md).

**Chahine relaxation.** Suppose channel $i$ has a weighting function peaking at level $z_i$, with $z_1, \dots, z_m$ distinct, and measured radiances $I_i^{\mathrm{obs}} > 0$. Given a positive, bounded, continuous profile $T^{(k)}$ built from level values $T^{(k)}(z_i)$ by a fixed interpolation rule that preserves positivity (for example piecewise linear in $\ln p$), define

$$
B_{\nu_i}\bigl(T^{(k+1)}(z_i)\bigr) = B_{\nu_i}\bigl(T^{(k)}(z_i)\bigr)\,\frac{I_i^{\mathrm{obs}}}{I_{\nu_i}[T^{(k)}]}, \qquad i = 1, \dots, m .
$$

The computed radiance $I_{\nu_i}[T^{(k)}]$ is a convex combination of positive Planck radiances, hence positive, so the ratio is positive; since $T \mapsto B_\nu(T)$ is a strictly increasing bijection of $(0, \infty)$ onto $(0, \infty)$, each $T^{(k+1)}(z_i)$ is a well-defined positive temperature. A profile is a fixed point exactly when it reproduces all $m$ observed radiances. Convergence is not guaranteed in general: it depends on sharply peaked, well-separated weighting functions, and with noisy data the iteration is stopped once residuals reach the noise level.

## Depends on

- [Nadir satellite thermal radiance weighting function and convex normalization](nadir-satellite-radiance-weighting-function.md)

## Proof depends on

- [Nadir satellite thermal radiance weighting function and convex normalization](nadir-satellite-radiance-weighting-function.md)

## Sources

- M. T. Chahine, Inverse Problems in Radiative Transfer: Determination of Atmospheric Parameters, J. Atmos. Sci. 27 (1970), 960–967, [DOI:10.1175/1520-0469(1970)027<0960:IPIRTD>2.0.CO;2](https://doi.org/10.1175/1520-0469%281970%29027%3C0960:IPIRTD%3E2.0.CO;2)
- C. D. Rodgers, Inverse Methods for Atmospheric Sounding: Theory and Practice, World Scientific (2000), Section 1.2, [DOI:10.1142/3171](https://doi.org/10.1142/3171)
