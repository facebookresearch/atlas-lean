# Per-cycle tumor exponent, saturating bolus

This page computes how the proliferating tumor pool changes over one dosing cycle. In this case a periodic bolus peaks above the saturation level of a threshold pharmacodynamic model and decays below the effect threshold before the next dose.

**Model.** Proliferating tumor cells $x_1$ grow exponentially at rate $\beta_1 > 0$ (below the switch to linear growth) and are damaged by drug at rate $\gamma(u)$, where $u(t)$ is plasma concentration:

$$\dot x_1 = \beta_1 x_1 - \gamma(u)\, x_1.$$

The pharmacodynamic effect is a piecewise-linear threshold (hybrid) model approximating a sigmoidal $E_{\max}$ curve:

$$\gamma(u) = \begin{cases} 0, & u < \underline\theta,\\ q\,(u - \underline\theta), & \underline\theta \le u < \overline\theta,\\ q\,(\overline\theta - \underline\theta), & u \ge \overline\theta, \end{cases}$$

with $q > 0$ and $E_{\max} = q(\overline\theta - \underline\theta)$. Here $\underline\theta < \overline\theta$ are the concentration at which the drug starts to act and the concentration at which its effect saturates. The saturated phase is the time during which $u \ge \overline\theta$. A bolus every $\tau$ produces $u(t) = \zeta e^{-\lambda_d (t - k\tau)}$ on $[k\tau, (k+1)\tau)$ (no accumulation), with elimination rate $\lambda_d > 0$. In this formula, $\zeta$ is the concentration just after each bolus and $k = 0, 1, 2, \dots$ counts cycles.

**Proposition.** Suppose the concentration falls below $\underline\theta$ within the cycle, that is $\ln(\zeta/\underline\theta)/\lambda_d \le \tau$. Integrating the equation for $x_1$ over the cycle gives $x_1((k+1)\tau) = x_1(k\tau)\, e^{\Psi}$. For $\zeta > \overline\theta$ the same computation, with the saturated phase, gives $\Psi = \beta_1 \tau + \frac{q}{\lambda_d}\big[\overline\theta\ln\overline\theta - \underline\theta \ln\underline\theta - (1 + \ln\zeta)(\overline\theta - \underline\theta)\big]$. The regimen shrinks the proliferating pool over each cycle iff $\Psi < 0$.

## Expansion

On each cycle the equation for $x_1$ is scalar and linear, so $\ln\big(x_1((k+1)\tau)/x_1(k\tau)\big) = \beta_1\tau - \int_{k\tau}^{(k+1)\tau} \gamma(u(t))\,dt$. The drug acts only while $u \ge \underline\theta$, which lasts $T = \ln(\zeta/\underline\theta)/\lambda_d$. With fixed total drug intake, $\zeta$ grows linearly with $\tau$. Rare large doses waste drug above saturation and leave long drug-free regrowth. So $\Psi < 0$ holds only in an intermediate window of schedules ("drug efficacy regions"), and slower elimination enlarges it.

## Sources

- X. Li, L. Qian, M. L. Bittner, E. R. Dougherty, "A Systems Biology Approach in Therapeutic Response Study for Different Dosing Regimens: a Modeling Study of Drug Effects on Tumor Growth using Hybrid Systems", Cancer Informatics 11 (2012) 41, section "Drug effect analysis", Case 1 ($\zeta_i > \overline\theta$), Equations (25)-(31), <https://doi.org/10.4137/cin.s8185>, PMCID PMC3298374.
