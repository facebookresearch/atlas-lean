# Second-order perturbation algorithm

This page states the procedure that computes the second-order approximation of
[the volatility terms vanish to first order in the state](vanishing-first-order-volatility-terms.md) for a model
$\mathbb{E}_tf(y_{t+1}, y_t, x_{t+1}, x_t) = 0$, as the source implements it. No claim is made that a solution exists or is unique beyond what is
stated below.

**Inputs.**

- The function $f$ and the matrix $\eta$ ($n_x \times n_\epsilon$).
- The non-stochastic steady state $(\bar y, \bar x)$, a solution of $f(\bar y, \bar y, \bar x, \bar x) = 0$.
- The first and second derivatives of $f$ at $(\bar y, \bar y, \bar x, \bar x)$, which the source computes with the MATLAB Symbolic Math toolbox and evaluates at the steady state.

**Steps.**

1. *First order.* Let $A = [f_{x'}\ f_{y'}]$ and $B = -[f_x\ f_y]$, both $n \times n$. Compute an ordered generalized Schur decomposition
    $Q^*AZ = S$, $Q^*BZ = T$ (with $Q, Z$ unitary and $S, T$ upper triangular). Order it so that the first $n_x$ generalized eigenvalues
    $\lambda_i = t_{ii}/s_{ii}$ satisfy $|\lambda_i| < 1$ and the rest do not. This is Klein's method; the source calls Klein's programs. If exactly $n_x$
    eigenvalues are stable and the leading $n_x \times n_x$ block $Z_{11}$ of $Z$ is invertible, set

    $$g_x = Z_{21}Z_{11}^{-1},\qquad h_x = Z_{11}S_{11}^{-1}T_{11}Z_{11}^{-1} .$$

    Otherwise stop: the procedure returns no stable first-order solution.

2. *Second order in the state.* Solve the linear system $F_{xx}(\bar x, 0) = 0$ of the volatility page, part 3, for $g_{xx}, h_{xx}$.
3. *Second order in $\sigma$.* Solve the linear system $F_{\sigma\sigma}(\bar x, 0) = 0$ of the same part for $g_{\sigma\sigma}, h_{\sigma\sigma}$. Set
    $g_\sigma = h_\sigma = g_{x\sigma} = h_{x\sigma} = 0$, by parts 1–2 of that page.

4. *Output.* $g_x, h_x, g_{xx}, h_{xx}, g_{\sigma\sigma}, h_{\sigma\sigma}$.

The procedure is a single pass with no iteration: $(f, \eta, \bar y, \bar x) \to$ derivatives at the steady state

$$\to (g_x, h_x) \to (g_{xx}, h_{xx}) \to (g_{\sigma\sigma}, h_{\sigma\sigma}) \to$$

output.

**First-order step.** In step 1, $(g_x, h_x)$ solves $F_x(\bar x, 0) = 0$, and the eigenvalues of $h_x$ are $\lambda_1, \dots, \lambda_{n_x}$, all of modulus
less than one. $g_x$ and $h_x$ are real when $f$ is real.

The source (Section 4) implements these steps in MATLAB programs (gx_hx.m, gxx_hxx.m, gss_hss.m) and computes the derivatives of $f$ with the Symbolic Math toolbox (anal_deriv.m, num_eval.m).

## Depends on

- [Volatility terms vanish to first order in the state](vanishing-first-order-volatility-terms.md)

## Proof depends on

None.

## Sources

- S. Schmitt-Grohé and M. Uribe, "Solving dynamic general equilibrium models using a second-order approximation to the policy function", *Journal of Economic Dynamics and Control* 28:755–775, 2004, <https://doi.org/10.1016/S0165-1889(03)00043-5>:
    - Section 3.1 and footnote 6 (printed p.760);
    - Section 4, 4.1–4.2 and footnote 12 (printed pp.764–765).

- P. Klein, "Using the generalized Schur form to solve a multivariate linear rational expectations model", *Journal of Economic Dynamics and Control* 24:1405–1423, 2000.
