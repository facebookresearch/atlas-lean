# Counterclockwise hysteresis of the effect-compartment model

Coupling a unimodal plasma drug concentration profile to a first-order effect compartment and a strictly increasing response function produces a strictly counterclockwise hysteresis loop in the concentration–effect plane.

**Theorem.** Let $C_p : [0, \infty) \to [0, \infty)$ be continuously differentiable with $C_p(0) = 0$, strictly increasing on $[0, t_{\max}]$ to a unique peak $C_{\max} = C_p(t_{\max}) > 0$ ($t_{\max} > 0$), strictly decreasing on $[t_{\max}, \infty)$, and $\lim_{t \to \infty} C_p(t) = 0$. Fix equilibration rate $k_{e0} > 0$ and let $C_e(t)$ be the [effect-compartment concentration](../../pharmacodynamic-response-models/effect-conc.md) starting from $C_e(0) = 0$ and solving $\dot{C}_e = k_{e0}(C_p - C_e)$. Let $E : [0, \infty) \to \mathbb{R}$ be any strictly increasing static response function (such as a [Hill response](../../pharmacodynamic-response-models/response-strict-mono-on.md) with positive increment).

**1. (Delayed effect peak.)** $C_e$ attains a unique maximum at a time $t_e > t_{\max}$ where $C_e(t_e) = C_p(t_e) < C_{\max}$, with $C_e(t) < C_p(t)$ on $(0, t_e)$ and $C_e(t) > C_p(t)$ on $(t_e, \infty)$.

**2. (Counterclockwise hysteresis loop.)** For every concentration level $c \in (0, C_{\max})$, let $t_1 \in (0, t_{\max})$ and $t_2 \in (t_{\max}, \infty)$ be the unique rising and falling times with $C_p(t_1) = C_p(t_2) = c$. Then $C_e(t_1) < C_e(t_2)$ and consequently

$$E\bigl(C_e(t_1)\bigr) < E\bigl(C_e(t_2)\bigr).$$

**Proof sketch.** By [the effect-compartment lag equation](../../pharmacodynamic-response-models/has-deriv-at-effect-conc.md), $C_e(t) = k_{e0} \int_0^t e^{-k_{e0}(t-s)} C_p(s)\,ds$. For $t \in (0, t_{\max}]$, strict monotonicity gives $C_p(s) < C_p(t)$ for $s < t$, hence $C_e(t) < C_p(t)(1 - e^{-k_{e0} t}) < C_p(t)$ and $\dot{C}_e(t) > 0$. Since $C_p(t) \to 0$ while $C_e(t_{\max}) > 0$, there is a first crossing $t_e > t_{\max}$ with $C_e(t_e) = C_p(t_e)$ and $\dot{C}_e(t_e) = 0$. Putting $h(t) = C_e(t) - C_p(t)$ gives $(e^{k_{e0} t} h(t))' = -e^{k_{e0} t} \dot{C}_p(t) \ge 0$ on $(t_{\max}, \infty)$, and since $C_p$ is strictly decreasing on $[t_{\max}, \infty)$, for every $t > t_e$ we have

$$e^{k_{e0} t} h(t) = \int_{t_e}^t e^{k_{e0} s}\bigl(-\dot{C}_p(s)\bigr)\,ds \ge e^{k_{e0} t_e}\bigl(C_p(t_e) - C_p(t)\bigr) > 0,$$

so $h(t) > 0$ for all $t > t_e$, proving (1). For (2), if $c \in [C_p(t_e), C_{\max})$ then $t_1 < t_{\max} < t_2 \le t_e$ and $C_e$ is strictly increasing on $[0, t_e]$, so $C_e(t_1) < C_e(t_2)$; if $c \in (0, C_p(t_e))$ then $t_1 < t_e < t_2$, so $C_e(t_1) < C_p(t_1) = c = C_p(t_2) < C_e(t_2)$. Strict monotonicity of $E$ yields $E(C_e(t_1)) < E(C_e(t_2))$.

## Expansion

Statement prerequisites:

- [Effect-compartment concentration](../../pharmacodynamic-response-models/effect-conc.md)
- [For a positive increment the response is strictly increasing](../../pharmacodynamic-response-models/response-strict-mono-on.md)

Proof prerequisites:

- [Effect-compartment concentration](../../pharmacodynamic-response-models/effect-conc.md)
- [The effect concentration solves the lag equation](../../pharmacodynamic-response-models/has-deriv-at-effect-conc.md)
- [For a positive increment the response is strictly increasing](../../pharmacodynamic-response-models/response-strict-mono-on.md)

## Sources

- L. B. Sheiner, D. R. Stanski, S. Vozeh, R. D. Miller, and J. Ham, "Simultaneous modeling of pharmacokinetics and pharmacodynamics: application to d-tubocurarine", *Clinical Pharmacology and Therapeutics* 25(3) (1979), 358–371, <https://doi.org/10.1002/cpt1979253358>.
- J. Gabrielsson and D. Weiner, *Pharmacokinetic and Pharmacodynamic Data Analysis: Concepts and Applications*, 5th ed., Swedish Pharmaceutical Press (2016), Chapter 3 (effect-compartment equilibration and counterclockwise hysteresis), <https://www.worldcat.org/oclc/962189448>.
