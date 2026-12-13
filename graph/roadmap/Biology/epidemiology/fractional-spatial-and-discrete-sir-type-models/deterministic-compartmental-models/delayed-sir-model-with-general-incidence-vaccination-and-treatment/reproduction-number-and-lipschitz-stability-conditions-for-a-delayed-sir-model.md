# Reproduction number and Lipschitz stability conditions for a delayed SIR model with vaccination and treatment

**Model.** Let $x, y, z$ be susceptible, infected and recovered numbers, with delays $\eta$ (vaccination), $\tau$ (infection) and $\delta$ (treatment):

$$\begin{aligned}
x' &= a - b f(x,y) - dx - c\,v(x(t-\eta)) + \alpha z,\\
y' &= b_1 f(x(t-\tau), y) - r\,p(y) - d_1 y,\\
z' &= r\,p(y(t-\delta)) - \alpha z,
\end{aligned}$$

with positive constants. The incidence $f$, vaccination $v$ and treatment $p$ are nonnegative and $C^1$, $f(0,y) = f(x,0) = 0$, $v(0) = p(0) = 0$, $f$ is increasing in each argument, $v$ and $p$ are increasing, and they satisfy the Lipschitz bounds

$$|f(x,y) - f(\bar x,\bar y)| \le K_3|x-\bar x| + K_4|y-\bar y|,$$

$$M_1|x-\bar x| \le |v(x) - v(\bar x)| \le M_2|x-\bar x|, \qquad L_1|y-\bar y| \le |p(y) - p(\bar y)| \le L_2|y-\bar y|.$$

Typical choices are $f = xy$, $xy/(1+bx)$, $xy/(1+ay)$, $p(y) = y$ or $y/(a+y)$, $v(x) = x$.

**Reproduction number.** The disease-free equilibrium is $(x^*, 0, 0)$, with $x^* > 0$ the disease-free susceptible level defined by $a = dx^* + c\,v(x^*)$ (an equilibrium because $f(x,0) = p(0) = 0$). The next-generation matrix is scalar and

$$R_0 = \frac{b_1 f_y(x^*, 0)}{r\,p'(0) + d_1}.$$

## Remarks

**The source's version.** Theorem 3.4 prints that for $R_0<1$ the system "will be locally stable provided the condition $\dfrac{r}{\alpha}e^{-\lambda \delta}\dfrac{dp(0)}{d y_\delta}< 1$ holds true". As printed, it fails: see the Expansion.

**The source's version.** Theorem 4.1 (preprint numbering; Theorem 5 of the published article) states that the endemic equilibrium "is globally asymptotically stable (in the absence of time lags), provided the functions $f$, $v$, and $p$ satisfy the Lipschitz conditions and the parameters of the system satisfy the conditions $b K_1 -b_1 K_3 +d+c M_ 1>0$ and $b K_2-b_1 K_4+ r L_1+r L_2+d_1 >0$", where $K_1, K_2$ are lower Lipschitz constants of $f$. As printed, it fails: see the Expansion.

## Expansion

- Check (derived, not stated in the source) that, since $f_x(x^*,0) = 0$, the characteristic equation of the linearization at the disease-free equilibrium factors as $\big(\lambda - b_1 f_y(x^*,0) + r p'(0) + d_1\big)(\lambda+\alpha)\big(\lambda + d + c\,v'(x^*)\,e^{-\lambda\eta}\big) = 0$, so that the equilibrium is unstable if $R_0 > 1$ and, if $R_0 < 1$ and either $\eta = 0$ or $c\,v'(x^*) < d$, locally asymptotically stable for all $\tau, \delta \ge 0$; the condition printed in Theorem 3.4 plays no role.
- Check (derived, not stated in the source) that a lower Lipschitz bound for $f$ forces $K_1 = 0$, because $f(x,0) = 0$, that there is no endemic equilibrium when $d_1 + rL_1 > b_1K_4$, and that under the conditions printed in Theorem 4.1 an endemic equilibrium cannot attract the solutions in the invariant set $\{y = 0\}$.

Statement prerequisites:

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Sources

- Sushil Pathak and Venkata Ratnam Kota, "An influential study of a time-delayed epidemic model incorporating vaccination and treatment interventions", *Advances in Continuous and Discrete Models* 2025 (2025), 57, <https://doi.org/10.1186/s13662-025-03920-0>. Preprint version: arXiv:2307.00339 (2023), Section 2 (system (2), conditions (3)), Section 3.3 ($R_0$), Theorem 3.4 and Theorem 4.1 (both quoted under Remarks), <https://doi.org/10.48550/arXiv.2307.00339>.
