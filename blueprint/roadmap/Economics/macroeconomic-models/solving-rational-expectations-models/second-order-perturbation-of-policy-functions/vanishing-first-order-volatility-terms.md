# Volatility terms vanish to first order in the state

Let $f : \mathbb{R}^{n_y}\times\mathbb{R}^{n_y}\times\mathbb{R}^{n_x}\times\mathbb{R}^{n_x} \to \mathbb{R}^{n}$, $n = n_x + n_y$, and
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

Consequently the second-order Taylor expansions of $g$ and $h$ at $(\bar x, 0)$ have the same linear and quadratic
coefficients in $x - \bar x$ as the non-stochastic model and differ from it only through
$\tfrac12 g_{\sigma\sigma}\sigma^2$ and $\tfrac12 h_{\sigma\sigma}\sigma^2$; the coefficients $g_{xx}, h_{xx}$ solve the linear system
$F_{xx}(\bar x, 0) = 0$ and $g_{\sigma\sigma}, h_{\sigma\sigma}$ the linear system $F_{\sigma\sigma}(\bar x, 0) = 0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Schmitt-Grohé and M. Uribe, "Solving dynamic general equilibrium models using a second-order approximation to the policy function", *Journal of Economic Dynamics and Control* 28:755–775, 2004, <https://doi.org/10.1016/S0165-1889(03)00043-5>:
    - Section 2, equations (1)–(3) and footnote 4;
    - Section 3, equations (4)–(8) and Theorem 1, with the paragraphs deriving it ("if a unique solution exists").
