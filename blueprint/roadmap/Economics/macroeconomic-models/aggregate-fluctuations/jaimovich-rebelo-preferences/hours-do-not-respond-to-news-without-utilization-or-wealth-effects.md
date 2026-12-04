# Hours do not respond to news without utilization or wealth effects

Consider the planner's problem of the economy with [Jaimovich–Rebelo utility](jaimovich-rebelo-utility.md) in the GHH case $\gamma = 0$, so $X_t \equiv 1$ after normalization. The resource constraint is

$$A_t(u_tK_t)^{1-\alpha}N_t^\alpha = C_t + I_t/z_t,$$

with capital accumulation $K_{t+1} = I_t[1 - \phi(I_t/I_{t-1})] + [1 - \delta(u_t)]K_t$ and $0 < \alpha < 1$. Fix capital utilization at $u_t = 1$, with constant depreciation $\delta$. At an interior optimum of
the planner's problem, the first-order conditions for $C_t$ and $N_t$ are

$$(C_t - \psi N_t^\theta)^{-\sigma} = \lambda_t,\qquad \theta\psi N_t^{\theta-1} = \alpha A_tK_t^{1-\alpha}N_t^{\alpha-1},$$

where $\lambda_t$ is the multiplier on the resource constraint. Hence

$$N_t = \Bigl(\frac{\alpha A_tK_t^{1-\alpha}}{\theta\psi}\Bigr)^{1/(\theta-\alpha)},$$

so hours and output at date $t$ depend only on $(A_t, K_t)$. Suppose that at date $t$ agents learn about a future change in $A$ or $z$, while $A_t$, $z_t$ and the predetermined $K_t$ are
unchanged. Then $N_t$ and $Y_t$ are unchanged, and $C_t$ and $I_t$ move in opposite directions.

*Proof.* With $\gamma = 0$ and $X \equiv 1$, the period utility is $(C - \psi N^\theta)^{1-\sigma}/(1-\sigma)$ up to a constant, and $C_t, N_t$ enter only the date-$t$ resource constraint.

- *First-order conditions.* Differentiating the Lagrangian in $C_t$ gives the first condition. Differentiating in $N_t$ gives

    $$(C_t - \psi N_t^\theta)^{-\sigma}\theta\psi N_t^{\theta-1} = \lambda_t\alpha A_tK_t^{1-\alpha}N_t^{\alpha-1}.$$

    Dividing by the first condition gives the second.

- *Hours.* The second condition solves for $N_t$ as stated, since $\theta > 1 > \alpha$.
- *Output.* With $u_t = 1$, $Y_t = A_tK_t^{1-\alpha}N_t^\alpha$ is then also a function of $(A_t, K_t)$.
- *Consumption and investment.* The resource constraint $C_t + I_t/z_t = Y_t$, with $Y_t$ and $z_t$ fixed, makes $C_t$ and $I_t$ move in opposite directions. $\square$

The source states this as its equation (15) and the discussion after it. It argues that positive news lowers $\lambda_t$, so that consumption rises and investment falls. That
direction of $\lambda_t$ is a property of the full dynamic solution, which is not derived here. The general first-order conditions (7)–(12) are not restated here. Nor
are the model's numerical responses to news (Figure 2, Table 1, Sections III–IV), which are held. The calibration in the source fixes the elasticity of $\delta'$ and $\varphi''(1)$, but
not the steady-state depreciation rate or utilization level, so the responses cannot be reproduced from the banked text alone. The proof is this page's own.

## Depends on

- [Jaimovich–Rebelo utility](jaimovich-rebelo-utility.md)

## Proof depends on

None.

## Sources

- N. Jaimovich and S. Rebelo, "Can news about the future drive the business cycle?", *American Economic Review* 99(4):1097–1118, 2009, <https://doi.org/10.1257/aer.99.4.1097>, Section I, equations (3)–(6), and Section II.A, equations (13)–(15) and the paragraph after (15).
