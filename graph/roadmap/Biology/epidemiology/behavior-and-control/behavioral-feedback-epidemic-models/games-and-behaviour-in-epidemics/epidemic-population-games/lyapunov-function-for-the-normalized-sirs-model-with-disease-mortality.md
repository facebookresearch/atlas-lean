# Lyapunov function for the normalized SIRS model with disease mortality

**Model.** Let $I(t)$ and $R(t)$ be the infectious and recovered fractions of a population whose size changes according to $\dot N = (g - \delta I)N$, where $g = \theta - \zeta$ is births minus natural deaths, with birth rate $\theta \ge 0$ and any real natural death rate $\zeta$, and $\delta>0$ is the disease death rate. With transmission rate $\mathcal B$, recovery rate $\gamma$ and any real waning-immunity rate $\psi$, the normalized SIRS dynamics are

$$
\begin{aligned}
\dot I &= (\mathcal B S + \delta I - \sigma)\, I, \\
\dot R &= \gamma I - \omega R + \delta R I,
\end{aligned}
$$

with $S = 1 - I - R$, $\sigma = g + \gamma + \zeta + \delta$ and $\omega = g + \psi + \zeta$. Disease deaths remove infected individuals from the denominator, which produces the extra terms $\delta I^2$ and $\delta RI$ absent from the model with $\delta = 0$. A *solution* is a pair $(I, R)$ of real functions satisfying these equations at every $t \ge 0$, with right derivatives at $t = 0$. Assume $\delta<\omega$, $\delta<\gamma$ and $\sigma<\mathcal B$.

Write

$$
\hat I = \frac{b - \sqrt{\Delta}}{2\delta(\mathcal B - \delta)}, \qquad
\hat R = \Bigl(1 - \frac{\sigma}{\mathcal B}\Bigr) - \Bigl(1 - \frac{\delta}{\mathcal B}\Bigr)\hat I,
$$

where $b = \gamma\mathcal B + \omega(\mathcal B - \delta) + \delta(\mathcal B - \sigma)$ and $\Delta = b^2 - 4\delta\omega(\mathcal B - \delta)(\mathcal B - \sigma)$, let $a = \mathcal B/(\gamma + \delta\hat R)$, and

$$
\mathcal V(I,R) = (I - \hat I) + \hat I\ln\frac{\hat I}{I} + \frac{a}{2}(R - \hat R)^2, \qquad
\mathcal W(I, R) = -(\mathcal B - \delta)(I - \hat I)^2 - a(\omega - \delta I)(R - \hat R)^2 .
$$

**Theorem.**

1. *(Endemic equilibrium.)* $\Delta > 0$, and $(\hat I, \hat R)$ is the unique solution in $(0,1]\times[0,1]$ of

    $$\mathcal B - \sigma = \mathcal B(I + R) - \delta I, \qquad 0 = \gamma I - \omega R + \delta R I;$$

    moreover $\hat I + \hat R \le 1$.
2. *(Lyapunov function.)* Along every solution, at every time $t \ge 0$ with $I(t) > 0$, $\tfrac{d}{dt}\mathcal V(I(t), R(t)) = \mathcal W(I(t), R(t))$ (a right derivative at $t = 0$).
3. On $(0,1]\times[0,1]$, $\mathcal W \le 0$, with equality only at $(\hat I, \hat R)$.
4. *(Existence.)* From every initial state in $(0,1]\times[0,1]$ there is a solution.
5. *(Stability.)* $(\hat I, \hat R)$ is Lyapunov stable: for every $\varepsilon > 0$ there is $\eta > 0$ such that every solution starting within sup-distance $\eta$ of $(\hat I, \hat R)$ stays within $\varepsilon$ of it at all times $t \ge 0$.
6. *(Global attraction.)* Every solution starting in $(0,1]\times[0,1]$ converges to $(\hat I, \hat R)$.

So the endemic equilibrium is globally asymptotically stable on $(0,1]\times[0,1]$.

## Remarks

The source's claims beyond the statement above. Section III.A introduces the parameters with "let $\theta$ and $\zeta$ be the birth rate and the natural death rate (from all epidemic-unrelated causes), respectively". Section III.C, after (13), concludes: "Hence, if $\delta < \omega$ then (13) is negative definite, which implies that $\mathcal V$ is indeed a Lyapunov function in the domain of interest $(0, 1] \times [0, 1]$."

## Sources

- Jair Certorio, Nuno C. Martins, Richard J. La, "Epidemic Population Games With Nonnegligible Disease Death Rate", IEEE Control Systems Letters 6 (2022), 3229–3234, <https://doi.org/10.1109/lcsys.2022.3183477>. Published version of arXiv:2204.00953, cited next; locators there refer to the arXiv version.
- Jair Certório, Nuno C. Martins, Richard J. La, "Epidemic Population Games With Nonnegligible Disease Death Rate", arXiv 2022: Section III (modified SIRS model and the birth rate $\theta$ in III.A, Assumption 3, the endemic-equilibrium formulas, the Lyapunov function and its derivative, and the stability conclusion after (13) in III.C), Remark 3 and the Appendix ((29), and $\sigma = \bar\sigma + g > \delta$). <https://doi.org/10.48550/arXiv.2204.00953>
