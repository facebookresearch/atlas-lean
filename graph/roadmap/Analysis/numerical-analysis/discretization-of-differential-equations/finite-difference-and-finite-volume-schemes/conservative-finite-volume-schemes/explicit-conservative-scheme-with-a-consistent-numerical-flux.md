# Explicit conservative scheme with a consistent numerical flux

Let $f : \mathbb{R} \to \mathbb{R}$ be a flux function, let $p, q \ge 0$ be integers, and let
$F : \mathbb{R}^{p+q+1} \to \mathbb{R}$ be a function, the numerical flux. Fix a mesh width $\Delta x > 0$ and a mesh
ratio $\lambda > 0$, and put $\Delta t = \lambda \, \Delta x$. Given initial values $U^0 = (U_j^0)_{j \in \mathbb{Z}}$ in
$\mathbb{R}$, the explicit scheme in conservation form with numerical flux $F$ defines $U^n = (U_j^n)_{j \in \mathbb{Z}}$
for $n = 0, 1, 2, \dots$ by

$$
U_j^{n+1} = U_j^n - \lambda \bigl( F_{j+1/2}^n - F_{j-1/2}^n \bigr), \qquad
F_{j+1/2}^n = F(U_{j-p}^n, \dots, U_{j+q}^n) \qquad (j \in \mathbb{Z}, \ n \ge 0),
$$

so that $F_{j-1/2}^n = F(U_{j-p-1}^n, \dots, U_{j+q-1}^n)$. The values $U_j^n$ approximate the solution of
$u_t + f(u)_x = 0$ on the cell $[(j - \tfrac{1}{2}) \Delta x, (j + \tfrac{1}{2}) \Delta x)$ at time $t_n = n \Delta t$.

- The numerical flux $F$ is **consistent** with $f$ if $F(u, \dots, u) = f(u)$ for every $u \in \mathbb{R}$.
- The numerical flux $F$ is **Lipschitz** if there is a constant $L \ge 0$ with
  $|F(v) - F(w)| \le L \max_{-p \le i \le q} |v_i - w_i|$ for all $v = (v_{-p}, \dots, v_q)$ and
  $w = (w_{-p}, \dots, w_q)$ in $\mathbb{R}^{p+q+1}$.
- The **piecewise-constant approximation** of the scheme is the function
  $u_{\Delta x} : \mathbb{R} \times [0, \infty) \to \mathbb{R}$ with $u_{\Delta x}(x, t) = U_j^n$ whenever
  $(j - \tfrac{1}{2}) \Delta x \le x < (j + \tfrac{1}{2}) \Delta x$ and $n \Delta t \le t < (n + 1) \Delta t$.

When $p = q = 0$, the numerical flux has one argument, a consistent numerical flux equals $f$, and the scheme reads
$U_j^{n+1} = U_j^n - \lambda \bigl( f(U_j^n) - f(U_{j-1}^n) \bigr)$.

## Remarks

The three-point case $p = 0$, $q = 1$ has the update form of the
[conservative three-point finite-volume scheme](conservative-three-point-finite-volume-scheme.md); here $F$ may be
discontinuous.

## Depends on

None.

## Proof depends on

None.

## Sources

- V. Linders and P. Birken, Locally conservative and flux consistent iterative methods, *SIAM Journal on Scientific Computing*, 2024, <https://doi.org/10.1137/22M1503348> (published version not read; unverified); preprint: [arXiv:2206.10943v1](https://arxiv.org/abs/2206.10943v1), Section 2.2, equation (2) and Definitions 1 and 2, p. 4: conservation form with a numerical flux of $p + q + 1$ arguments, and consistency as Lipschitz continuity in each argument together with $F(u, \dots, u) = f(u)$. The source states these for systems and for fluxes evaluated at the new time level, and says that local conservation applies to explicit and implicit discretizations alike. Separating the Lipschitz bound from consistency, writing it with one constant and the maximum over the arguments, and allowing $p = q = 0$ (the source takes $p + q > 0$) are this page's choices.
- T. Gallouët, R. Herbin and J.-C. Latché, On the weak consistency of finite volumes schemes for conservation laws on general meshes, *SeMA Journal* 76 (2019) 581–594, <https://doi.org/10.1007/s40324-019-00194-x>, authors' version: HAL open archive ([hal-02055794v2](https://hal.science/hal-02055794v2)), Section 5, equations (5.2) and (5.4), pp. 8–9 of that version: the explicit finite-volume scheme in conservation form with a numerical flux on each cell face, and the piecewise-constant function built from the cell values. The half-open cells and time intervals above are this page's convention.
