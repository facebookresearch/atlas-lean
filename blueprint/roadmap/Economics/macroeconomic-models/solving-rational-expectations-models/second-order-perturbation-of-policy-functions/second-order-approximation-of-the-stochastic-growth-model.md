# Second-order approximation of the stochastic growth model

In the one-sector stochastic growth model with CRRA utility, the equilibrium conditions are

$$c_t^{-\gamma} = \beta\,\mathbb{E}_t\bigl[c_{t+1}^{-\gamma}\bigl(\alpha A_{t+1}k_{t+1}^{\alpha-1} + 1 - \delta\bigr)\bigr],\qquad c_t + k_{t+1} = A_tk_t^\alpha + (1 - \delta)k_t,\qquad \ln A_{t+1} = \rho\ln A_t + \tilde\eta\sigma\epsilon_{t+1}$$

for $t \ge 0$, given $k_0$ and $A_0$. Here $0 < \beta < 1$, $0 < \alpha < 1$, $0 < \delta \le 1$, $\gamma > 0$ and $|\rho| < 1$. With $y_t = \ln c_t$ and
$x_t = (\ln k_t, \ln A_t)$ the conditions take the form $\mathbb{E}_tf(y_{t+1}, y_t, x_{t+1}, x_t) = 0$ with $n_y = 1$, $n_x = 2$,
$\eta = (0, \tilde\eta)^\top$ and

$$f = \begin{pmatrix} e^{-\gamma y_t} - \beta e^{-\gamma y_{t+1}}\bigl(\alpha e^{x^2_{t+1}}e^{(\alpha-1)x^1_{t+1}} + 1 - \delta\bigr)\\ e^{y_t} + e^{x^1_{t+1}} - e^{x^2_t}e^{\alpha x^1_t} - (1 - \delta)e^{x^1_t}\\ x^2_{t+1} - \rho x^2_t\end{pmatrix}.$$

The non-stochastic steady state has $\bar A = 1$, $\bar k = \bigl((1/\beta - 1 + \delta)/\alpha\bigr)^{1/(\alpha-1)}$ and $\bar c = \bar k^\alpha - \delta\bar k$.
(The source writes the model in levels, $x_t = (k_t, \ln A_t)$, in its Section 2 and in logs for its example.)

## Worked example (numerical)

Take $\beta = 0.95$, $\delta = 1$, $\alpha = 0.3$, $\rho = 0$, $\gamma = 2$, and unit shock scale $\tilde\eta = 1$, $\sigma = 1$. An independent implementation of
the [second-order perturbation algorithm](second-order-perturbation-algorithm.md) gives $\bar y = -0.8734$, $\bar x = (-1.7932, 0)$, and

$$g_x = (0.2525,\ 0.8417),\qquad h_x = \begin{pmatrix}0.4191 & 1.3970\\ 0 & 0\end{pmatrix},$$

$$g_{xx}(\cdot,\cdot,1) = (-0.0051,\ -0.0171),\qquad g_{xx}(\cdot,\cdot,2) = (-0.0171,\ -0.0569),$$

$$h_{xx}(\cdot,\cdot,1) = \begin{pmatrix}-0.0070 & -0.0233\\ 0 & 0\end{pmatrix},\qquad h_{xx}(\cdot,\cdot,2) = \begin{pmatrix}-0.0233 & -0.0778\\ 0 & 0\end{pmatrix},$$

$$g_{\sigma\sigma} = -0.1921,\qquad h_{\sigma\sigma} = (0.4820,\ 0) .$$

These equal the source's printed coefficients (a numerical observation). The source's statement that they coincide with those of Sims (2000) is held, not checked here. The source's calibration lists no shock standard
deviation; its $\sigma$-coefficients are reproduced with unit scale, the choice used here. In log deviations
$\hat c_t = \ln(c_t/\bar c)$, $\hat k_t = \ln(k_t/\bar k)$ and $\hat A_t = \ln A_t$, this is

$$\hat c_t = 0.2525\hat k_t + 0.8417\hat A_t + \tfrac12\bigl[-0.0051\hat k_t^2 - 0.0341\hat k_t\hat A_t - 0.0569\hat A_t^2 - 0.1921\sigma^2\bigr],$$

$$\hat k_{t+1} = 0.4191\hat k_t + 1.3970\hat A_t + \tfrac12\bigl[-0.0070\hat k_t^2 - 0.0467\hat k_t\hat A_t - 0.0778\hat A_t^2 + 0.4820\sigma^2\bigr].$$

This is a numerical computation with finite-difference derivatives of $f$, accurate to the digits shown; it is not a theorem.

## Depends on

- [Second-order perturbation algorithm](second-order-perturbation-algorithm.md)

## Proof depends on

None.

## Sources

- S. Schmitt-Grohé and M. Uribe, "Solving dynamic general equilibrium models using a second-order approximation to the policy function", *Journal of Economic Dynamics and Control* 28:755–775, 2004, <https://doi.org/10.1016/S0165-1889(03)00043-5>:
    - Section 2, the growth-model example (printed p.758);
    - Section 5.1 (printed pp.766–767).
