# Lyapunov function for the normalized SIRS model with disease mortality

**Model.** Let $I(t)$ and $R(t)$ be the infectious and recovered fractions of a population whose size changes according to $\dot N = (g - \delta I)N$, where $g = \theta - \zeta$ is births minus natural deaths, with birth rate $\theta \ge 0$ and natural death rate $\zeta$, and $\delta>0$ is the disease death rate. With transmission rate $\mathcal B$, recovery rate $\gamma$ and waning-immunity rate $\psi$, the normalized SIRS dynamics are

$$
\begin{aligned}
\dot I &= (\mathcal B S + \delta I - \sigma)\, I, \\
\dot R &= \gamma I - \omega R + \delta R I,
\end{aligned}
$$

with $S = 1 - I - R$, $\sigma = g + \gamma + \zeta + \delta$ and $\omega = g + \psi + \zeta$. Disease deaths remove infected individuals from the denominator, which produces the extra terms $\delta I^2$ and $\delta RI$ absent from the model with $\delta = 0$. Assume $\delta<\omega$, $\delta<\gamma$ and $\sigma<\mathcal B$.

**Endemic equilibrium.** The endemic equilibrium $(\hat I_{\mathcal B},\hat R_{\mathcal B})$ is the unique solution in $(0,1]\times[0,1]$ of

$$
\mathcal B - \sigma = \mathcal B(\hat I + \hat R) - \delta\hat I, \qquad 0 = \gamma\hat I - \omega\hat R + \delta\hat R\hat I ,
$$

and it satisfies $\hat I_{\mathcal B} + \hat R_{\mathcal B}\le 1$. Explicitly,

$$
\hat I_{\mathcal B} = \frac{b_{\mathcal B} - \sqrt{\Delta}}{2\delta(\mathcal B - \delta)}, \qquad
\hat R_{\mathcal B} = \Bigl(1 - \frac{\sigma}{\mathcal B}\Bigr) - \Bigl(1 - \frac{\delta}{\mathcal B}\Bigr)\hat I_{\mathcal B},
$$

where $b_{\mathcal B} = \gamma\mathcal B + \omega(\mathcal B - \delta) + \delta(\mathcal B - \sigma)$ and $\Delta = b_{\mathcal B}^2 - 4\delta\omega(\mathcal B - \delta)(\mathcal B - \sigma)$, which is positive.

**Lyapunov function.** Fix $\mathcal B = \beta^*>\delta$ with endemic equilibrium $(I^*,R^*)$, and let $a = \beta^*/(\gamma + \delta R^*)$. The function

$$
\mathcal V(I,R) = (I - I^*) + I^*\ln\frac{I^*}{I} + \frac{a}{2}(R - R^*)^2
$$

satisfies, along solutions,

$$
\frac{d}{dt}\mathcal V(I,R) = -(\beta^* - \delta)(I - I^*)^2 - a(\omega - \delta I)(R - R^*)^2 .
$$

Since $\delta<\omega$, this is $\le 0$ on $(0,1]\times[0,1]$, with equality only at $(I^*,R^*)$, so $\mathcal V$ is a Lyapunov function on $(0,1]\times[0,1]$ and the endemic equilibrium is asymptotically stable.

## Remarks

Certório, Martins and La (Section III.A) call $\theta$ the birth rate, which presupposes $\theta \ge 0$, and leave its sign implicit. Their Appendix uses $\sigma = \bar\sigma + g > \delta$; as $g = \theta - \zeta$ and $\bar\sigma = \gamma + \zeta + \delta$ (Section III.A), $\sigma = \theta + \gamma + \delta$, so this holds exactly when $\theta + \gamma > 0$, which $\theta \ge 0$ ensures since $\gamma > \delta > 0$ (Assumption 3). The statement assumes $\theta \ge 0$. Without it the equilibrium clause can fail: $\theta = -4$, $\zeta = 0$, $\gamma = 2$, $\psi = 10$, $\delta = 1$ and $\mathcal B = 2$ satisfy the other assumptions, with $\omega = 6$ and $\sigma = -1$, yet the equilibrium equations, which reduce to $I + 2R = 3$ and $R = 2I/(6 - I)$, have no solution in $(0,1]\times[0,1]$ (derived here, not stated in the source).

That $\Delta > 0$ is the Appendix's (29), which bounds $\Delta$ below by $(\gamma\mathcal B)^2 + 2\gamma\mathcal B\bigl(\omega(\mathcal B - \delta) + \delta(\mathcal B - \sigma)\bigr)$; the rest of the equilibrium clause is Remark 3, proved in the Appendix. The stability conclusion is the source's (Section III.C): from (13) it concludes that $\mathcal V$ is a Lyapunov function in the domain of interest $(0,1]\times[0,1]$, which it uses to establish the asymptotic stability of $(I^*,R^*)$.

## Expansion

Using the equilibrium relations, rewrite the system as $\dot I = \bigl(\beta^*(R^* - R) + (\beta^* - \delta)(I^* - I)\bigr)I$ and $\dot R = (\gamma + \delta R^*)(I - I^*) - (\omega - \delta I)(R - R^*)$. The Volterra term contributes $(1 - I^*/I)\dot I = (I - I^*)\bigl(\beta^*(R^* - R) + (\beta^* - \delta)(I^* - I)\bigr)$. The quadratic term contributes $a(R - R^*)\dot R$. The weight $a$ is chosen so that the cross terms $\pm\beta^*(I - I^*)(R - R^*)$ cancel exactly, leaving two negative squares. This modifies the O'Regan–Kelly–Korobeinikov–Wake Lyapunov function to account for disease mortality: the self-damping coefficients become $\beta^* - \delta$ and $\omega - \delta I$, hence the requirement that $\delta$ be moderate. The same function, with $(I^*,R^*)$ replaced by the moving target $(\hat I_{\mathcal B},\hat R_{\mathcal B})$, is the epidemic part of the Lyapunov function used for epidemic population games.

## Sources

- Jair Certorio, Nuno C. Martins, Richard J. La, "Epidemic Population Games With Nonnegligible Disease Death Rate", IEEE Control Systems Letters 6 (2022), 3229–3234, <https://doi.org/10.1109/lcsys.2022.3183477>. Published version of arXiv:2204.00953, cited next; locators there refer to the arXiv version.
- Jair Certório, Nuno C. Martins, Richard J. La, "Epidemic Population Games With Nonnegligible Disease Death Rate", arXiv 2022: Section III (modified SIRS model and the birth rate $\theta$ in III.A, Assumption 3, the endemic-equilibrium formulas, the Lyapunov function and its derivative, and the stability conclusion after (13) in III.C), Remark 3 and the Appendix ((29), and $\sigma = \bar\sigma + g > \delta$). <https://doi.org/10.48550/arXiv.2204.00953>
