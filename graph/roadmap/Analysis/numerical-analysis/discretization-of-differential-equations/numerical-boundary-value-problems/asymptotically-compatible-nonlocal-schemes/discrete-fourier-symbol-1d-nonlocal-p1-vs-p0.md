# Exact discrete Fourier symbols for one-dimensional nonlocal P1 FEM and P0 schemes

On a uniform grid $x_j = j h$ at fixed ratio $r = \delta / h > 0$, Poisson summation yields exact discrete Fourier symbols for both $P_1$ Galerkin FEM and $P_0$ Galerkin/collocation discretizations of $-L_\delta$; the $P_1$ symbol converges to $k^2$ for every $r > 0$ because $\operatorname{sinc}^4$ suppresses aliased high frequencies.

Let $h > 0$, $r > 0$, and $\delta = r h$. Let $c : [-1, 1] \to [0, \infty)$ be measurable, even, and normalized by $\int_{-1}^1 t^2 c(t)\,dt = 2$, with continuum symbol $\sigma_\delta(\xi)$ as defined for the uniform-grid operator. Write $\operatorname{sinc}(z) = \sin(z)/z$ for $z \neq 0$ and $\operatorname{sinc}(0) = 1$. On the discrete Fourier mode $u_j = e^{i k j h}$ ($k \in \mathbb{R}$), define the per-cell mass and stiffness symbols

$$
\widehat{M}^{(p)}(k) = \frac{1}{h} \sum_{n \in \mathbb{Z}} M^{(p)}_{0,n} e^{i k n h}, \qquad \widehat{A}^{(p)}(k) = \frac{1}{h} \sum_{n \in \mathbb{Z}} A^{(p)}_{0,n} e^{i k n h} \qquad (p \in \{0, 1\}).
$$

**(1) Exact $P_1$ Galerkin FEM symbol and local limit.** For every normalized kernel $c$ (including singular kernels with $c \notin L^1([-1, 1])$) and every $r > 0$,

$$
\widehat{M}^{(1)}(k) = \frac{2 + \cos(k h)}{3} = 1 - \frac{2}{3}\sin^2\!\Bigl(\frac{k h}{2}\Bigr), \qquad \widehat{A}^{(1)}(k) = \sum_{m \in \mathbb{Z}} \operatorname{sinc}^4\!\Bigl(\frac{k h}{2} + \pi m\Bigr)\,\sigma_\delta\!\Bigl(k + \frac{2\pi m}{h}\Bigr).
$$

For every fixed $r > 0$ and every $k \in \mathbb{R}$, every aliased term $m \neq 0$ vanishes as $O(h^2 / m^2)$, yielding the exact local limit

$$
\lim_{\substack{h, \delta \to 0 \\ \delta / h = r}} \frac{\widehat{A}^{(1)}(k)}{\widehat{M}^{(1)}(k)} = k^2.
$$

**(2) Exact $P_0$ Galerkin and integer-$r$ cell-center collocation symbols.** Assume $c \in L^1([-1, 1])$. For $P_0$ Galerkin FEM, $\widehat{M}^{(0)}(k) = 1$ and

$$
\widehat{A}^{(0)}(k) = \sum_{m \in \mathbb{Z}} \operatorname{sinc}^2\!\Bigl(\frac{k h}{2} + \pi m\Bigr)\,\sigma_\delta\!\Bigl(k + \frac{2\pi m}{h}\Bigr).
$$

For the constant kernel $c(t) = 3\,\mathbf{1}_{[-1, 1]}(t)$ and any integer $r \ge 1$, both $P_0$ Galerkin FEM and exact cell-center piecewise-constant collocation $-L_{\delta, h}^{P_0, \mathrm{coll}}$ share the exact closed-form discrete Fourier symbol

$$
\widehat{A}^{(0)}(k) = \widehat{L}^{P_0, \mathrm{coll}}_{\delta, h}(k) = \frac{6}{r^3 h^2}\left(2 \sum_{n=1}^{r-1} \sin^2\!\Bigl(\frac{n k h}{2}\Bigr) + \sin^2\!\Bigl(\frac{r k h}{2}\Bigr)\right).
$$

## Depends on

- [One-dimensional uniform-grid nonlocal diffusion discretizations](nonlocal-1d-uniform-grid-p0-and-p1-discretizations.md)
- [Fourth-order Taylor local limit of one-dimensional nonlocal diffusion](nonlocal-1d-diffusion-c4-taylor-local-limit.md)
- [Poisson summation formula for functions with power decay](../../../../harmonic-analysis/fourier-series/poisson-summation-formula.md)

## Proof depends on

- [One-dimensional uniform-grid nonlocal diffusion discretizations](nonlocal-1d-uniform-grid-p0-and-p1-discretizations.md)
- [Fourth-order Taylor local limit of one-dimensional nonlocal diffusion](nonlocal-1d-diffusion-c4-taylor-local-limit.md)
- [Poisson summation formula for functions with power decay](../../../../harmonic-analysis/fourier-series/poisson-summation-formula.md)

## Sources

- [X. Tian and Q. Du, *Analysis and Comparison of Different Approximations to Nonlocal Diffusion and Linear Peridynamic Equations*, SIAM J. Numer. Anal. 51(6) (2013), 3458–3482](https://doi.org/10.1137/13091631x), Sections 3.1, 4.1, and 4.2.
- [X. Tian and Q. Du, *Asymptotically Compatible Schemes and Applications to Robust Discretization of Nonlocal Models*, SIAM J. Numer. Anal. 52(4) (2014), 1641–1665](https://doi.org/10.1137/130942644), Section 2.2.
