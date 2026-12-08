# Second-order approximation of the stochastic growth model

In the one-sector stochastic growth model with CRRA utility, the equilibrium conditions are

$$c_t^{-\gamma} = \beta\,\mathbb{E}_t\bigl[c_{t+1}^{-\gamma}\bigl(\alpha A_{t+1}k_{t+1}^{\alpha-1} + 1 - \delta\bigr)\bigr],\qquad c_t + k_{t+1} = A_tk_t^\alpha + (1 - \delta)k_t,\qquad \ln A_{t+1} = \rho\ln A_t + \tilde\eta\sigma\epsilon_{t+1}$$

for $t \ge 0$, given $k_0$ and $A_0$. The page assumes $0 < \beta < 1$, $0 < \alpha < 1$, $0 < \delta \le 1$, $\gamma > 0$ and $|\rho| < 1$. With $y_t = \ln c_t$ and
$x_t = (\ln k_t, \ln A_t)$ the conditions take the form $\mathbb{E}_tf(y_{t+1}, y_t, x_{t+1}, x_t) = 0$ with $n_y = 1$, $n_x = 2$,
$\eta = (0, \tilde\eta)^\top$ and

$$f = \begin{pmatrix} e^{-\gamma y_t} - \beta e^{-\gamma y_{t+1}}\bigl(\alpha e^{x^2_{t+1}}e^{(\alpha-1)x^1_{t+1}} + 1 - \delta\bigr)\\ e^{y_t} + e^{x^1_{t+1}} - e^{x^2_t}e^{\alpha x^1_t} - (1 - \delta)e^{x^1_t}\\ x^2_{t+1} - \rho x^2_t\end{pmatrix}.$$

At the source's calibration ($\beta = 0.95$, $\delta = 1$, $\alpha = 0.3$, $\rho = 0$, $\gamma = 2$) the non-stochastic steady state is $\bar A = 1$, $\ln\bar k = -1.7932$ and $\ln\bar c = -0.8734$.
(The source writes the model in levels, $x_t = (k_t, \ln A_t)$, in its Section 2 and in logs for its example.)

## Depends on

- [Second-order perturbation algorithm](second-order-perturbation-algorithm.md)

## Proof depends on

None.

## Sources

- S. Schmitt-Grohé and M. Uribe, "Solving dynamic general equilibrium models using a second-order approximation to the policy function", *Journal of Economic Dynamics and Control* 28:755–775, 2004, <https://doi.org/10.1016/S0165-1889(03)00043-5>:
    - Section 2, the growth-model example (printed p.758);
    - Section 5.1 (printed pp.766–767).
