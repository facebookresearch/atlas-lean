# Volatility terms vanish to first order in the state

Let

$$f : \mathbb{R}^{n_y}\times\mathbb{R}^{n_y}\times\mathbb{R}^{n_x}\times\mathbb{R}^{n_x} \to \mathbb{R}^{n} ,$$

$n = n_x + n_y$, and
consider the model $\mathbb{E}_t f(y_{t+1}, y_t, x_{t+1}, x_t) = 0$, where $x_t = (x^1_t, x^2_t)$ are predetermined, the
exogenous block follows $x^2_{t+1} = \Lambda x^2_t + \tilde\eta\sigma\epsilon_{t+1}$ with $\epsilon_t$ i.i.d., of bounded support,
mean zero and identity covariance, all eigenvalues of $\Lambda$ of modulus less than one, and $\sigma \ge 0$. Let the
solution be given by

$$y_t = g(x_t, \sigma),\qquad x_{t+1} = h(x_t, \sigma) + \eta\sigma\epsilon_{t+1},\qquad \eta = \begin{pmatrix}0\\ \tilde\eta\end{pmatrix},$$

with $g, h$ twice differentiable, and let $(\bar x, \bar y)$ be the non-stochastic steady state, $f(\bar y, \bar y, \bar x, \bar x) = 0$,
so $\bar y = g(\bar x, 0)$ and $\bar x = h(\bar x, 0)$. Write

$$F(x, \sigma) = \mathbb{E}\, f\bigl(g(h(x,\sigma) + \eta\sigma\epsilon', \sigma), g(x, \sigma), h(x, \sigma) + \eta\sigma\epsilon', x\bigr),$$

which vanishes identically.

1. $F_\sigma(\bar x, 0) = 0$ is a linear homogeneous system of $n$ equations in the $n$ unknowns $(g_\sigma(\bar x, 0), h_\sigma(\bar x, 0))$;
    if it has a unique solution, $g_\sigma(\bar x, 0) = 0$ and $h_\sigma(\bar x, 0) = 0$.

2. Given that, $F_{\sigma x}(\bar x, 0) = 0$ is a linear homogeneous system of $n n_x$ equations in the unknowns
    $(g_{x\sigma}(\bar x, 0), h_{x\sigma}(\bar x, 0))$; if it has a unique solution, $g_{x\sigma}(\bar x, 0) = 0$ and $h_{x\sigma}(\bar x, 0) = 0$.

3. (Second-order coefficients.) Write $v = (y', y, x', x) \in \mathbb{R}^{2n_y + 2n_x}$ for the arguments of $f$, and let $f_v$ (an $n \times (2n_y + 2n_x)$
    matrix) and the Hessians $\nabla^2 f_i$ ($i = 1, \dots, n$) be evaluated at $(\bar y, \bar y, \bar x, \bar x)$, with $g_x$ ($n_y \times n_x$) and $h_x$ ($n_x \times n_x$)
    the first-order coefficients, given as a solution of $F_x(\bar x, 0) = 0$, that is of the $n n_x$ quadratic equations

    $$f_{y'}g_xh_x + f_yg_x + f_{x'}h_x + f_x = 0 ;$$

    the source takes the solution associated with non-explosive paths (all eigenvalues of $h_x$ of modulus less than one), computed as in
    the [second-order perturbation algorithm](second-order-perturbation-algorithm.md). For a third-order array $T$ with entries $T_{\cdot ab}$ write $T[u, w]$ for the vector
    $\sum_{a,b} T_{\cdot ab}u_aw_b$, and let $\eta_\varphi$ be the $\varphi$-th column of $\eta$. Then:

    - $F_{xx}(\bar x, 0) = 0$ is the system, for $i = 1, \dots, n$ and $j, k = 1, \dots, n_x$,

        $$v_{x,j}^\top\,\nabla^2 f_i\, v_{x,k} + f_{i,y'}\bigl(g_{xx}[h_{x,j}, h_{x,k}] + g_x h_{xx,jk}\bigr) + f_{i,y}\,g_{xx,jk} + f_{i,x'}\,h_{xx,jk} = 0,$$

        where $v_{x,j} = (g_xh_{x,j},\ g_{x,j},\ h_{x,j},\ e_j)$, $h_{x,j}$ and $g_{x,j}$ are the $j$-th columns and $e_j$ is the $j$-th unit vector: $n n_x^2$
        equations, linear in the $n n_x^2$ unknowns $g_{xx}$ ($n_y n_x^2$ entries) and $h_{xx}$ ($n_x n_x^2$ entries);

    - given parts 1–2, $F_{\sigma\sigma}(\bar x, 0) = 0$ is the system, for $i = 1, \dots, n$,

        $$\sum_\varphi w_\varphi^\top\,\nabla^2 f_i\, w_\varphi + f_{i,y'}\Bigl(\sum_\varphi g_{xx}[\eta_\varphi, \eta_\varphi] + g_xh_{\sigma\sigma} + g_{\sigma\sigma}\Bigr) + f_{i,y}\,g_{\sigma\sigma} + f_{i,x'}\,h_{\sigma\sigma} = 0,$$

        where $w_\varphi = (g_x\eta_\varphi,\ 0,\ \eta_\varphi,\ 0)$: $n$ equations, linear in the $n$ unknowns $g_{\sigma\sigma} \in \mathbb{R}^{n_y}$ and $h_{\sigma\sigma} \in \mathbb{R}^{n_x}$.

     When the coefficient matrix of a system is nonsingular, it determines those coefficients uniquely. The second-order Taylor expansions of $g$
     and $h$ at $(\bar x, 0)$ then have the same linear and quadratic coefficients in $x - \bar x$ as the non-stochastic model and differ from it only
     through $\tfrac12 g_{\sigma\sigma}\sigma^2$ and $\tfrac12 h_{\sigma\sigma}\sigma^2$.

*Proof of part 3.* $F(x, \sigma) = \mathbb{E}f(v(x, \sigma, \epsilon'))$ with

$$v = (g(h(x, \sigma) + \eta\sigma\epsilon', \sigma),\ g(x, \sigma),\ h(x, \sigma) + \eta\sigma\epsilon',\ x);$$

the
support of $\epsilon'$ is bounded, so derivatives pass under the expectation. By the chain rule

$$\partial^2 f_i(v)/\partial x_j\partial x_k = v_{x,j}^\top\nabla^2 f_i\,v_{x,k} + f_{i,v}\,v_{x,jk},$$

and at $(\bar x, 0)$, $v_{x,j}$ is as stated and

$$v_{x,jk} = (g_{xx}[h_{x,j}, h_{x,k}] + g_xh_{xx,jk},\ g_{xx,jk},\ h_{xx,jk},\ 0),$$

which gives the first system. In $\sigma$, using $g_\sigma = h_\sigma = 0$ and
$g_{x\sigma} = h_{x\sigma} = 0$ from parts 1–2, $v_\sigma = (g_x\eta\epsilon',\ 0,\ \eta\epsilon',\ 0)$ and

$$v_{\sigma\sigma} = (g_{xx}[\eta\epsilon', \eta\epsilon'] + g_xh_{\sigma\sigma} + g_{\sigma\sigma},\ g_{\sigma\sigma},\ h_{\sigma\sigma},\ 0);$$

taking expectations with
$\mathbb{E}\,\epsilon'\epsilon'^\top = I$ turns the quadratic terms into the sums over $\varphi$, which gives the second system. Both are affine in the stated
unknowns, because those enter only through $f_v\,v_{xx}$ and $f_v\,v_{\sigma\sigma}$. $\square$

## Depends on

None.

## Proof depends on

- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Chain rule for Jacobian matrices](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
## Sources

- S. Schmitt-Grohé and M. Uribe, "Solving dynamic general equilibrium models using a second-order approximation to the policy function", *Journal of Economic Dynamics and Control* 28:755–775, 2004, <https://doi.org/10.1016/S0165-1889(03)00043-5>:
    - Section 2, equations (1)–(3) and footnote 4;
    - Section 3, equations (4)–(8) and Theorem 1, with the paragraphs deriving it ("if a unique solution exists").
