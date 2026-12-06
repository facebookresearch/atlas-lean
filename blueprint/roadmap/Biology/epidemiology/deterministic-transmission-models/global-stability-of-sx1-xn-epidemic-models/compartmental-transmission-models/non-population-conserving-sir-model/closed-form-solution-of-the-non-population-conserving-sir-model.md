# Closed-form solution of the non-population-conserving SIR model

**Model (SIR-NC).** With infection rate $\lambda > 0$ and total removal rate $\gamma > 0$ (recovery, death, quarantine), and $S(0) > 0$, $I(0) > 0$,

$$\dot S = -\lambda\,\frac{I S}{S + I}, \qquad \dot I = \lambda\,\frac{I S}{S + I} - \gamma I,$$

and any removed sub-compartment with rate $\beta < \gamma$ (for example recoveries) is recovered by quadrature, $R(t) = \beta\int_0^t I(s)\,ds$. An outbreak occurs (initially $\dot I > 0$) iff $\lambda/\gamma > 1 + I(0)/S(0)$.

**Theorem.** Let $C = S(0)/I(0)$ and $\lambda \ne \gamma$. Then

$$I(t) = I(0)\Big(\frac{1 + C e^{-(\lambda - \gamma)t}}{1 + C}\Big)^{-\frac{\lambda}{\lambda - \gamma}} e^{-\gamma t}, \qquad S(t) = S(0)\Big(\frac{e^{(\lambda - \gamma)t} + C}{1 + C}\Big)^{-\frac{\lambda}{\lambda - \gamma}},$$

and, for $\lambda > \gamma$, the infected curve peaks at

$$T_{\max} = \frac{\Big(\log\Big[C\,\dfrac{\lambda - \gamma}{\gamma}\Big]\Big)^+}{\lambda - \gamma},$$

while for $\lambda < \gamma$ the infected curve decreases from the start and $T_{\max} = 0$.

For time-dependent rates $\lambda(t) \ge 0$, $\gamma(t) > 0$, $t \ge 0$, that are piecewise continuous (continuous except at finitely many jumps in each bounded interval, as piecewise-constant rates are), and a solution $S(t), I(t)$ that is continuous and satisfies the equations at every $t \ge 0$ at which $\lambda$ and $\gamma$ are continuous, $I(t) = I(0)\exp\Big(\int_0^t \Big[\frac{\lambda(s)\, C e^{-\int_0^s(\lambda - \gamma)}}{1 + C e^{-\int_0^s(\lambda - \gamma)}} - \gamma(s)\Big] ds\Big)$. If $I$ attains its maximum over $t \ge 0$ at a time $T_{\max} > 0$ at which $\lambda$ and $\gamma$ are continuous, then $T_{\max}$ solves $\int_0^{T_{\max}} (\lambda - \gamma)\,dt = \big(\log[C(\lambda(T_{\max}) - \gamma(T_{\max}))/\gamma(T_{\max})]\big)^+$.

With infections imported at a constant rate $\nu \ge 0$ from other communities,

$$\dot S = -\lambda\,\frac{I S}{S + I} - \nu S, \qquad \dot I = \lambda\,\frac{I S}{S + I} + \nu S - \gamma I,$$

the solution is explicit up to one convolution integral: if $\lambda \ne \gamma$, $\lambda - \gamma + \nu \ne 0$ and $I(0)(\lambda - \gamma + \nu) + S(0)\nu \ne 0$, then, with $C_1 = \dfrac{S(0)(\lambda - \gamma)}{I(0)(\lambda - \gamma + \nu) + S(0)\nu}$ and $k = \lambda - \gamma + \nu$,

$$S(t) = S(0)\Big(\frac{1 + C_1 e^{-k t}}{1 + C_1}\Big)^{-\frac{\lambda}{\lambda - \gamma}} e^{-(\lambda + \nu)t},$$

$$I(t) = I(0)\Big(\frac{1 + C_1 e^{-k t}}{1 + C_1}\Big)^{-\frac{\lambda}{\lambda - \gamma}} e^{-\gamma t} + \nu \int_0^t \Big(\frac{1 + C_1 e^{-k t}}{1 + C_1 e^{-k s}}\Big)^{-\frac{\lambda}{\lambda - \gamma}} e^{-\gamma(t - s)}\, S(s)\,ds.$$

## Remarks

The source states its time-dependent formulas, Eq. (5), for any rates $\lambda(t), \gamma(t)$, $t \ge 0$, with no condition on the rates or on what a solution is, and applies its formulas to piecewise-constant rates (§2.1, Fig. 4). Its equation for $T_{\max}$ comes from setting $\dot I = 0$, and its solutions need not be maxima (the Remark after Theorem 1). As stated, the equation fails when the peak is at $T_{\max} = 0$ with $\lambda(0) < \gamma(0)$: for $\lambda \equiv 1$, $\gamma \equiv 2$, $S(0) = 9$ and $I(0) = 1$, $I$ decreases from the start, so $T_{\max} = 0$ and the left side is $0$, while the argument of the logarithm is $C(\lambda - \gamma)/\gamma = -9/2$. In the same way, the source's Theorem 1 gives the constant-rate $T_{\max}$ of Eq. (4) for every $\lambda \ne \gamma$, and for $\lambda < \gamma$ the argument of its logarithm is negative. Its Theorem 2 (§3.1, Eq. (10)) gives the formulas with imported infections with no condition on $\lambda$, $\gamma$ and $\nu$, which it defines as $p_e\mu_e \ge 0$; they fail without the three conditions above: for $\lambda = 1$, $\gamma = 2$ and $\nu = 1$, $1 + C_1 = 0$, and for $\lambda = 1$, $\gamma = 3$, $\nu = 1$ and $S(0) = I(0)$, $C_1$ is undefined.

## Expansion

The ratio $x = S/I$ satisfies $\dot x = \dot S/I - x\,\dot I/I = -\lambda x\frac{I + S}{S + I} + \gamma x = -(\lambda - \gamma)x$, so $x(t) = C e^{-(\lambda - \gamma)t}$. Substituting $S/(S + I) = x/(1 + x)$ makes the equations for $\ln I$ and $\ln S$ explicit quadratures, and $\int_0^t \frac{\lambda C e^{-(\lambda-\gamma)s}}{1 + C e^{-(\lambda-\gamma)s}}\,ds = -\frac{\lambda}{\lambda - \gamma}\ln\frac{1 + C e^{-(\lambda - \gamma)t}}{1 + C}$. The peak is where $\lambda x/(1 + x) = \gamma$, i.e. $x = \gamma/(\lambda - \gamma)$; it is at $t > 0$ iff $C(\lambda - \gamma)/\gamma > 1$, which is the outbreak condition. Unlike the population-conserving SIR model, where only an implicit first integral is available, removal shrinks the denominator and keeps the per-capita incidence a function of $S/I$ alone.

## Sources

- Vivek S. Borkar, D. Manjunath, "Revisiting SIR in the Age of COVID-19: Explicit Solutions and Control Problems", SIAM Journal on Control and Optimization 60 (2022), S370–S395, <https://doi.org/10.1137/20m1372913>. Published version of arXiv:2010.06445, cited next; locators there refer to the arXiv version.
- Vivek S. Borkar, D. Manjunath, "Revisiting SIR in the age of COVID-19: Explicit Solutions and Control Problems", arXiv:2010.06445v2 (2020). Section 1.2 (SIR-NC model), Section 2.1 (Eqs. (2)–(3), outbreak condition, Theorem 1 with Eqs. (4)–(5) and the Remark after it, piecewise-constant rates and Fig. 4), Section 3.1 (imported infections, Theorem 2, Eq. (10)). <https://doi.org/10.48550/arXiv.2010.06445>
