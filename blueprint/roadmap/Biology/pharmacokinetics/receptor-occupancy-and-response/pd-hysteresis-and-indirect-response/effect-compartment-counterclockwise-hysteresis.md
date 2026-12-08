# Counterclockwise hysteresis of the effect-compartment model

Coupling a unimodal plasma drug concentration profile to a first-order effect compartment and a strictly increasing response function produces a strictly counterclockwise hysteresis loop in the concentration–effect plane.

**Theorem.** Let $C_p : [0, \infty) \to [0, \infty)$ be continuously differentiable with $C_p(0) = 0$, strictly increasing on $[0, t_{\max}]$ to a unique peak $C_{\max} = C_p(t_{\max}) > 0$ ($t_{\max} > 0$), strictly decreasing on $[t_{\max}, \infty)$, and $\lim_{t \to \infty} C_p(t) = 0$. Fix equilibration rate $k_{e0} > 0$ and let $C_e(t)$ be the [effect-compartment concentration](../../pharmacodynamic-response-models/effect-conc.md) starting from $C_e(0) = 0$ and solving $\dot{C}_e = k_{e0}(C_p - C_e)$. Let $E : [0, \infty) \to \mathbb{R}$ be any strictly increasing static response function (such as a [Hill response](../../pharmacodynamic-response-models/response-strict-mono-on.md) with positive increment).

**1. (Delayed effect peak.)** $C_e$ attains a unique maximum at a time $t_e > t_{\max}$ where $C_e(t_e) = C_p(t_e) < C_{\max}$, with $C_e(t) < C_p(t)$ on $(0, t_e)$ and $C_e(t) > C_p(t)$ on $(t_e, \infty)$.

**2. (Counterclockwise hysteresis loop.)** For every concentration level $c \in (0, C_{\max})$, let $t_1 \in (0, t_{\max})$ and $t_2 \in (t_{\max}, \infty)$ be the unique rising and falling times with $C_p(t_1) = C_p(t_2) = c$. Then $C_e(t_1) < C_e(t_2)$ and consequently

$$E\bigl(C_e(t_1)\bigr) < E\bigl(C_e(t_2)\bigr).$$

## Sources

- L. B. Sheiner, D. R. Stanski, S. Vozeh, R. D. Miller, and J. Ham, "Simultaneous modeling of pharmacokinetics and pharmacodynamics: application to d-tubocurarine", *Clinical Pharmacology and Therapeutics* 25(3) (1979), 358–371, <https://doi.org/10.1002/cpt1979253358>.
- J. Gabrielsson and D. Weiner, *Pharmacokinetic and Pharmacodynamic Data Analysis: Concepts and Applications*, 5th ed., Swedish Pharmaceutical Press (2016), Chapter 3 (effect-compartment equilibration and counterclockwise hysteresis), <https://www.worldcat.org/oclc/962189448>.
