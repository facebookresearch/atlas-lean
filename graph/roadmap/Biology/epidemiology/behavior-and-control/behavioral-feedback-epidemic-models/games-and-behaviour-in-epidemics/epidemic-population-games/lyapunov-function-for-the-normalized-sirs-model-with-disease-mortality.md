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

Certório, Martins and La (Section III.A) call $\theta$ the birth rate, which presupposes $\theta \ge 0$, and leave its sign implicit. Their Appendix uses $\sigma = \bar\sigma + g > \delta$; as $g = \theta - \zeta$ and $\bar\sigma = \gamma + \zeta + \delta$ (Section III.A), $\sigma = \theta + \gamma + \delta$, so this holds exactly when $\theta + \gamma > 0$, which $\theta \ge 0$ ensures since $\gamma > \delta > 0$ (Assumption 3). The statement assumes $\theta \ge 0$. Without it the equilibrium clause can fail: $\theta = -4$, $\zeta = 0$, $\gamma = 2$, $\psi = 10$, $\delta = 1$ and $\mathcal B = 2$ satisfy the other assumptions, with $\omega = 6$ and $\sigma = -1$, yet the equilibrium equations, which reduce to $I + 2R = 3$ and $R = 2I/(6 - I)$, have no solution in $(0,1]\times[0,1]$.

That $\Delta > 0$ is the Appendix's (29), which bounds $\Delta$ below by $(\gamma\mathcal B)^2 + 2\gamma\mathcal B\bigl(\omega(\mathcal B - \delta) + \delta(\mathcal B - \sigma)\bigr)$; the rest of item 1 is Remark 3, with the equations (14) and the formulas (15) of Section III.D, proved in the Appendix. Items 2 and 3 are (10)–(13) of Section III.C, where the Lyapunov function is written at a transmission rate $\beta^*$ with endemic equilibrium $(I^*, R^*)$, here $\mathcal B$ and $(\hat I, \hat R)$. The source concludes from (13) that $\mathcal V$ is a Lyapunov function on $(0,1]\times[0,1]$ and uses it to establish the asymptotic stability of $(I^*,R^*)$; items 4–6, existence of solutions and global asymptotic stability by Lyapunov's direct method on the forward-invariant set $(0,1]\times[0,\infty)$, are not stated in the source.

## Proof sketch

Using the equilibrium relations, rewrite the system as $\dot I = \bigl(\mathcal B(\hat R - R) + (\mathcal B - \delta)(\hat I - I)\bigr)I$ and $\dot R = (\gamma + \delta\hat R)(I - \hat I) - (\omega - \delta I)(R - \hat R)$. The Volterra term contributes $(1 - \hat I/I)\dot I = (I - \hat I)\bigl(\mathcal B(\hat R - R) + (\mathcal B - \delta)(\hat I - I)\bigr)$. The quadratic term contributes $a(R - \hat R)\dot R$. The weight $a$ is chosen so that the cross terms $\pm\mathcal B(I - \hat I)(R - \hat R)$ cancel exactly, leaving two negative squares. This modifies the O'Regan–Kelly–Korobeinikov–Wake Lyapunov function to account for disease mortality: the self-damping coefficients become $\mathcal B - \delta$ and $\omega - \delta I$, hence the requirement that $\delta$ be moderate. The same function, with $(\hat I, \hat R)$ moving with the transmission rate, is the epidemic part of the Lyapunov function used for epidemic population games.

## Sources

- Jair Certorio, Nuno C. Martins, Richard J. La, "Epidemic Population Games With Nonnegligible Disease Death Rate", IEEE Control Systems Letters 6 (2022), 3229–3234, <https://doi.org/10.1109/lcsys.2022.3183477>. Published version of arXiv:2204.00953, cited next; locators there refer to the arXiv version.
- Jair Certório, Nuno C. Martins, Richard J. La, "Epidemic Population Games With Nonnegligible Disease Death Rate", arXiv 2022: Section III (modified SIRS model and the birth rate $\theta$ in III.A, Assumption 3, the endemic-equilibrium formulas, the Lyapunov function and its derivative, and the stability conclusion after (13) in III.C), Remark 3 and the Appendix ((29), and $\sigma = \bar\sigma + g > \delta$). <https://doi.org/10.48550/arXiv.2204.00953>
