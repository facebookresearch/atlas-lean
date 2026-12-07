# Second-order approximation of a two-country growth model

A planner maximizes

$$\mathbb{E}_0\sum_t\beta^t\Bigl[\frac{C_{1t}^{1-\gamma} - 1}{1 - \gamma} + \frac{C_{2t}^{1-\gamma} - 1}{1 - \gamma}\Bigr]$$

subject to

$$C_{1t} + C_{2t} + K_{1t+1} - (1 - \delta)K_{1t} + K_{2t+1} - (1 - \delta)K_{2t} = A_{1t}K_{1t}^\alpha + A_{2t}K_{2t}^\alpha,$$

with $\ln A_{it} = \rho\ln A_{it-1} + \tilde\eta\sigma\epsilon_{it}$, $i = 1, 2$, and independent standard normal $\epsilon_{it}$, $|\rho| < 1$. The competitive
allocation with complete asset markets solves this problem. Its optimality conditions are the resource constraint, $C_{1t} = C_{2t}$, and for $i = 1, 2$

$$C_{1t}^{-\gamma} = \beta\,\mathbb{E}_t\bigl[C_{1t+1}^{-\gamma}\bigl(\alpha A_{it+1}K_{it+1}^{\alpha-1} + 1 - \delta\bigr)\bigr].$$

With $x_t = (\ln K_{1t}, \ln K_{2t}, \ln A_{1t}, \ln A_{2t})$ and $y_t = (\ln C_{1t}, \ln C_{2t})$ these six conditions, with the two shock laws, are of the form
$\mathbb{E}_tf(y_{t+1}, y_t, x_{t+1}, x_t) = 0$ with $n_x = 4$ and $n_y = 2$. The non-stochastic steady state has $\bar A_i = 1$,
$\bar K = \bigl((1/\beta - 1 + \delta)/\alpha\bigr)^{1/(\alpha-1)}$ and $\bar C_i = \bar K^\alpha - \delta\bar K$.

## Worked example (numerical)

Take $\gamma = 2$, $\delta = 0.1$, $\alpha = 0.3$, $\rho = 0$, $\beta = 0.95$, and unit shock scale $\tilde\eta = 1$, $\sigma = 1$. Then
$(\bar K_i, \bar A_i, \bar C_i) = (2.6257, 1, 1.0733)$. An independent implementation of the
[second-order perturbation algorithm](second-order-perturbation-algorithm.md) gives, in log deviations
$s_t = (\hat K_{1t}, \hat K_{2t}, \hat A_{1t}, \hat A_{2t})$, $\hat K_{2t+1} = \hat K_{1t+1}$, $\hat C_{2t} = \hat C_{1t}$ and

$$\hat K_{1t+1} = (0.4440,\ 0.4440,\ 0.2146,\ 0.2146)\,s_t + \tfrac12 s_t^\top P s_t - \tfrac12\,0.166\,\sigma^2,$$

$$\hat C_{1t} = (0.2013,\ 0.2013,\ 0.0973,\ 0.0973)\,s_t + \tfrac12 s_t^\top Q s_t + \tfrac12\,0.406\,\sigma^2,$$

$$P = \begin{pmatrix}0.2178 & -0.1812 & -0.0232 & -0.0876\\ -0.1812 & 0.2178 & -0.0876 & -0.0232\\ -0.0232 & -0.0876 & 0.1723 & -0.0423\\ -0.0876 & -0.0232 & -0.0423 & 0.1723\end{pmatrix},\qquad Q = \begin{pmatrix}0.1013 & -0.0796 & -0.0093 & -0.0385\\ -0.0796 & 0.1013 & -0.0385 & -0.0093\\ -0.0093 & -0.0385 & 0.0787 & -0.0186\\ -0.0385 & -0.0093 & -0.0186 & 0.0787\end{pmatrix}.$$

These agree with the source's printed coefficients to the digits it prints (for $P$: 0.22, −0.18, −0.023, −0.088, 0.17, −0.042; for $Q$: 0.1, −0.08,
−0.0093, −0.038, 0.079, −0.019; linear terms 0.2 and 0.097). The source's statement that they match the analytical second-order approximation of Kim and Kim is held, not
checked here. The source's calibration lists no shock standard deviation; its $\sigma$-coefficients are reproduced with unit scale. This is a
numerical computation with finite-difference derivatives of $f$; it is not a theorem.

## Depends on

- [Second-order perturbation algorithm](second-order-perturbation-algorithm.md)

## Proof depends on

None.

## Sources

- S. Schmitt-Grohé and M. Uribe, "Solving dynamic general equilibrium models using a second-order approximation to the policy function", *Journal of Economic Dynamics and Control* 28:755–775, 2004, <https://doi.org/10.1016/S0165-1889(03)00043-5>, Section 5.2 (printed pp.767–769).
