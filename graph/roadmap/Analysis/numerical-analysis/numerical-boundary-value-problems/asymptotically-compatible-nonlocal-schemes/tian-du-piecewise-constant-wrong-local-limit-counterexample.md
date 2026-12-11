# Tian–Du counterexample: wrong local limit of piecewise-constant nonlocal discretizations

At every fixed ratio $r = \delta / h > 0$, piecewise-constant ($P_0$) Galerkin discretization of 1D nonlocal diffusion converges as $h, \delta \to 0$ to the wrong local limit $c_r u''(x)$ with $c_r > 1$, and, for the constant kernel $c = 3\,\mathbf{1}_{[-1, 1]}$, exact cell-center $P_0$ collocation also converges to the wrong limit at every integer $r \ge 1$.

Let $r > 0$ be fixed, set $\delta = r h$, and let $c \in L^1([-1, 1])$ be even, nonnegative, and normalized by $\int_{-1}^1 t^2 c(t)\,dt = 2$.

**(1) General wrong-limit factor for $P_0$ Galerkin FEM.** As $h, \delta \to 0$ with $\delta / h = r$ fixed, the $P_0$ Galerkin symbol satisfies for every $k \in \mathbb{R}$,

$$
\lim_{\substack{h, \delta \to 0 \\ \delta / h = r}} \widehat{A}^{(0)}(k) = c_r \, k^2, \qquad c_r = 1 + \frac{1}{2 \pi^2 r^2} \sum_{m=1}^{\infty} \frac{1}{m^2} \int_{-1}^{1} \bigl(1 - \cos(2 \pi m r t)\bigr)\,c(t)\,dt > 1.
$$

Because $c \ge 0$ is not identically zero and $1 - \cos(2\pi m r t) > 0$ a.e. on $[-1, 1]$ for every $m \ge 1$, the aliased sum is strictly positive, so $c_r > 1$ for every $r > 0$ and every normalized kernel $c \in L^1([-1, 1])$.

**(2) Explicit closed-form counterexample for constant kernel $c(t) = 3\,\mathbf{1}_{[-1, 1]}(t)$.** For every integer $r \ge 1$, both $P_0$ Galerkin FEM and exact cell-center piecewise-constant collocation $L_{\delta, h}^{P_0, \mathrm{coll}}$ yield the exact wrong local-limit factor

$$
c_r = 1 + \frac{1}{2 r^2} > 1 \qquad \Bigl(c_1 = \frac{3}{2},\quad c_2 = \frac{9}{8},\quad c_3 = \frac{19}{18}\Bigr).
$$

Equivalently, solving $-L_{\delta, h}^{P_0} u_{\delta, h} = f$ yields solutions converging as $h, \delta \to 0$ with fixed integer $\delta / h = r$ to the wrong limit $u_0 / c_r \neq u_0$ whenever $f \not\equiv 0$.

**(3) Contrast with $P_1$ FEM.** Because continuous piecewise-linear ($P_1$) finite elements reproduce linear polynomials, their Fourier symbol decays as $\operatorname{sinc}^4$ instead of $\operatorname{sinc}^2$, eliminating the $O(1)$ aliasing term and yielding $c_r^{(P_1)} = 1$ for every $r > 0$. Thus piecewise-constant Galerkin discretizations fail asymptotic compatibility unless linear polynomial reproduction (as in $P_1$ FEM) or moment-matching quadrature is used.

## Depends on

- [Asymptotic compatibility of nonlocal discretizations](asymptotic-compatibility-of-nonlocal-schemes.md)
- [Exact discrete Fourier symbols for one-dimensional nonlocal P1 FEM and P0 schemes](discrete-fourier-symbol-1d-nonlocal-p1-vs-p0.md)

## Proof depends on

- [Exact discrete Fourier symbols for one-dimensional nonlocal P1 FEM and P0 schemes](discrete-fourier-symbol-1d-nonlocal-p1-vs-p0.md)

## Sources

- [X. Tian and Q. Du, *Analysis and Comparison of Different Approximations to Nonlocal Diffusion and Linear Peridynamic Equations*, SIAM J. Numer. Anal. 51(6) (2013), 3458–3482](https://doi.org/10.1137/13091631x), Sections 3.1 and 4.1, Theorems 3.1 and 4.1.
- [X. Tian and Q. Du, *Asymptotically Compatible Schemes and Applications to Robust Discretization of Nonlocal Models*, SIAM J. Numer. Anal. 52(4) (2014), 1641–1665](https://doi.org/10.1137/130942644), Section 2.2.
- [X. Tian and Q. Du, *Asymptotically Compatible Schemes for Robust Discretization of Parametrized Problems with Applications to Nonlocal Models*, SIAM Review 62(1) (2020), 199–227](https://doi.org/10.1137/19m1296720), Section 1.2.
