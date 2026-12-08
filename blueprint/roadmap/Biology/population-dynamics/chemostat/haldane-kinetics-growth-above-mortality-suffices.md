# Haldane kinetics: growth above mortality suffices

This page considers the lumped chemostat with mortality when the specific growth rate follows Haldane kinetics, or more generally first rises and then falls. It asks whether the fortified feedback globally stabilizes an equilibrium when the growth rate at the inlet substrate concentration exceeds the mortality rate.

Consider the chemostat with mortality $\dot X = (p_0\mu(S) - b - D)X$, $\dot S = D(S_{\mathrm{in}}-S) - \mu(S)X$ on the open quadrant $(0,\infty)\times(0,S_{\mathrm{in}})$. Here $X$ is the biomass concentration, $S$ the limiting substrate concentration, $S_{\mathrm{in}} > 0$ the inlet substrate concentration, $D$ the dilution rate (the control input), $p_0 > 0$ a yield coefficient and $b \ge 0$ the mortality rate. The specific growth rate $\mu : [0,\infty) \to [0,\infty)$ is a bounded $C^1$ function with $\mu(0) = 0$ and $\mu(S) > 0$ for $S > 0$, and $\mu'$ is its derivative. An equilibrium $(X^*, S^*)$ in the open quadrant obtained with constant dilution $D^* > 0$ satisfies $p_0\mu(S^*) = b + D^*$ and $X^* = D^*(S_{\mathrm{in}}-S^*)/\mu(S^*)$. A feedback globally stabilizes $(X^*, S^*)$ when $(X^*, S^*)$ is a globally asymptotically stable equilibrium of the closed-loop system on the whole open quadrant.

Haldane kinetics is the growth rate $\mu(S) = MS/(K + S + aS^2)$ with constants $M, K, a > 0$. A growth rate is non-decreasing up to some $\hat S$ and non-increasing after it when there is $\hat S \in (0,\infty)$ with $\mu'(S) \ge 0$ for $0 \le S < \hat S$ and $\mu'(S) \le 0$ for $S > \hat S$. The fortified feedback, for constants $\delta > 0$ and $\alpha \in [0,1)$, is

$$ D(X,S) = \frac{D^*\mu(S)X}{\mu(S^*)X^*} + \frac{\delta b}{\mu(S^*)^{1+\alpha}} \begin{cases} |\mu(S)-\mu(S^*)|^{1+\alpha}, & S \le S^*, \\ 0, & S > S^*. \end{cases} $$

**Theorem.** Let $p_0 = 1$ and $\mu(S) = MS/(K + S + aS^2)$ with $M, K, a > 0$. Then, if $\mu(S_{\mathrm{in}}) > b$ the fortified feedback achieves global stabilization of $(X^*, S^*)$. The same holds for any $C^1$ growth rate that is non-decreasing up to some $\hat S$ and non-increasing after it, including all concave ones.

(The source states this clause as $\mu(S_{\mathrm{in}}) > b$, without $p_0$. For general $p_0$ the passage to $p_0\mu(S_{\mathrm{in}})$ needs an argument beyond substitution, so the clause is stated here for $p_0 = 1$, where the two forms agree.)

## Depends on

None.

## Proof depends on

- [Global feedback stabilization of the chemostat with mortality](global-feedback-stabilization-of-the-chemostat-with-mortality.md)

## Sources

- Iasson Karafyllis, Epiphane Loko, Miroslav Krstić, Antoine Chaillet, "Global stabilisation of chemostats with nonzero mortality and substrate dynamics", International Journal of Control 99 (2026), 3122–3142, <https://doi.org/10.1080/00207179.2026.2713102>. Published version of arXiv:2502.09310, cited next; locators there refer to the arXiv version.
- I. Karafyllis, E. Loko, M. Krstic, A. Chaillet, "Global Stabilization of Chemostats with Nonzero Mortality and Substrate Dynamics", arXiv:2502.09310 (2025), Section 2, discussion of Haldane kinetics after Theorem 2. <https://doi.org/10.48550/arXiv.2502.09310>
