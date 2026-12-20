# One-dimensional uniform-grid nonlocal diffusion discretizations

On $\mathbb{R}$ with uniform grid $x_j = j h$ and fixed ratio $r = \delta / h > 0$, the 1D nonlocal diffusion operator $L_\delta$ with symmetric normalized kernel $c$ induces exact piecewise-linear ($P_1$) Galerkin FEM, piecewise-constant ($P_0$) Galerkin FEM, and cell-center $P_0$ collocation operators.

Let $\delta > 0$ and let $c : [-1, 1] \to [0, \infty)$ be a measurable, even ($c(-t) = c(t)$ a.e.), nonnegative kernel normalized by

$$
\int_{-1}^{1} t^2 c(t)\,dt = 2.
$$

**(1) One-dimensional nonlocal diffusion operator and continuum symbol.** For $u \in C^2(\mathbb{R}) \cap L^\infty(\mathbb{R})$, define $L_\delta u$ via the absolutely convergent symmetrized second-difference integral

$$
L_\delta u(x) = \frac{1}{2 \delta^3} \int_{-\delta}^{\delta} \bigl(u(x + s) + u(x - s) - 2 u(x)\bigr)\,c\Bigl(\frac{s}{\delta}\Bigr)\,ds = \frac{1}{2 \delta^2} \int_{-1}^{1} \bigl(u(x + \delta t) + u(x - \delta t) - 2 u(x)\bigr)\,c(t)\,dt,
$$

which coincides with $\delta^{-3} \int_{-\delta}^{\delta} (u(x+s)-u(x)) c(s/\delta)\,ds$ whenever $c \in L^1([-1, 1])$ by evenness of $c$. Its associated symmetric nonnegative bilinear form for $-L_\delta$ is

$$
B_\delta(u, v) = \frac{1}{2 \delta^3} \int_{\mathbb{R}} \int_{-\delta}^{\delta} \bigl(u(x + s) - u(x)\bigr)\bigl(v(x + s) - v(x)\bigr)\,c\Bigl(\frac{s}{\delta}\Bigr)\,ds\,dx.
$$

On each plane wave $e_k(x) = e^{ikx}$ ($k \in \mathbb{R}$), $(-L_\delta e_k)(x) = \sigma_\delta(k) e^{ikx}$ with exact continuum Fourier symbol

$$
\sigma_\delta(k) = \frac{1}{\delta^2} \int_{-1}^{1} \bigl(1 - \cos(k \delta t)\bigr)\,c(t)\,dt \ge 0.
$$

**(2) Uniform-grid $P_1$ and $P_0$ discretizations.** Given mesh size $h > 0$ and ratio $r = \delta / h > 0$ on nodes $x_j = j h$ ($j \in \mathbb{Z}$), define three discretizations (building on the hat-function idea of [1D finite elements](../../finite-element-methods/finite-element-method-in-one-dimension/hat.md)):

- The **piecewise-linear ($P_1$) Galerkin FEM** uses the continuous hat basis $\phi_j^{(1)}(x) = \max(0, 1 - |x - j h| / h)$, yielding stiffness entries $A^{(1)}_{m,j} = B_\delta(\phi_j^{(1)}, \phi_m^{(1)})$ and mass entries $M^{(1)}_{m,j} = \int_{\mathbb{R}} \phi_j^{(1)}(x)\phi_m^{(1)}(x)\,dx$.
- For $c \in L^1([-1, 1])$, the **piecewise-constant ($P_0$) Galerkin FEM** uses the cell indicator basis $\phi_j^{(0)}(x) = \mathbf{1}_{[(j - 1/2)h,\, (j + 1/2)h]}(x)$, yielding $A^{(0)}_{m,j} = B_\delta(\phi_j^{(0)}, \phi_m^{(0)})$ and diagonal mass $M^{(0)}_{m,j} = h\,\delta_{m,j}$.
- For $c \in L^1([-1, 1])$, the **cell-center piecewise-constant ($P_0$) collocation operator** evaluates $L_\delta$ on the $P_0$ interpolant $(I_h^0 u)(y) = \sum_{j \in \mathbb{Z}} u_j \phi_j^{(0)}(y)$ at the cell centers $x_m = m h$:

$$
\bigl(L_{\delta, h}^{P_0, \mathrm{coll}} u\bigr)_m = L_\delta(I_h^0 u)(x_m) = \frac{1}{\delta^3} \sum_{n \in \mathbb{Z}} (u_{m+n} - u_m) \int_{[(n-1/2)h,\,(n+1/2)h] \cap [-\delta,\,\delta]} c\Bigl(\frac{s}{\delta}\Bigr)\,ds.
$$

## Depends on

- [Nonlocal diffusion operator and energy bilinear form](../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/nonlocal-vector-calculus-and-peridynamics/nonlocal-diffusion-operator-and-bilinear-form.md)

## Proof depends on

None.

## Sources

- [X. Tian and Q. Du, *Analysis and Comparison of Different Approximations to Nonlocal Diffusion and Linear Peridynamic Equations*, SIAM J. Numer. Anal. 51(6) (2013), 3458–3482](https://doi.org/10.1137/13091631x), Sections 2, 3.1, and 4.1.
- [X. Tian and Q. Du, *Asymptotically Compatible Schemes and Applications to Robust Discretization of Nonlocal Models*, SIAM J. Numer. Anal. 52(4) (2014), 1641–1665](https://doi.org/10.1137/130942644), Section 2.2.
