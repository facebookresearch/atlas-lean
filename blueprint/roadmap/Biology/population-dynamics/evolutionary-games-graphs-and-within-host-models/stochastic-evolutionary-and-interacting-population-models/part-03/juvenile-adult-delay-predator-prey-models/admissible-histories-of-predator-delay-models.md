# Admissible histories of predator delay models

This page asks which history functions on the first maturation interval $[0,\tau]$ of a juvenile–adult predator–prey delay system can come from an age-structured predator population with a nonnegative initial juvenile age distribution. Such histories are the physically admissible initial data of the delay system.

**Setting.** Prey $R(t)$ grow logistically with net growth rate $r>0$ and carrying capacity $K>0$. Predators are structured by age $a$ into juveniles ($a < \tau$, the maturation age) and adults ($a \ge \tau$), with constant per-capita death rates $\mu_1$ (juveniles) and $\mu_2$ (adults). Each class follows a Lotka–Sharpe (McKendrick–von Foerster) equation $\partial_tp + \partial_ap = -\mu p$ for the age density $p(a,t)$. Newborns are produced at the boundary $a = 0$ by adults at rate $b_2h(R,P_2)$, where $b_2$ is the adult fertility rate and $h$ is a continuous, nondecreasing function of food intake. Juveniles are not fertile. Let $P_1(t) = \int_0^\tau p\,da$ and $P_2(t) = \int_\tau^\infty p\,da$ be the total juvenile and adult predator populations. Write $h(t) = h(R(t),P_2(t))$. Let $g$ be the functional response, the rate at which prey die by predation, and let $\delta(P_1,P_2)$ be a nondecreasing function that gives how predation depends on the two predator classes. Both $g$ and $\delta$ are continuously differentiable. Let $p_1^0(a)$, $a \in [0,\tau]$, be the initial juvenile age distribution, a continuous function.

For $t < \tau$, integrating the PDE over the two age classes gives

$$\begin{aligned} R'(t) &= r\Bigl(1 - \frac{R(t)}{K}\Bigr)R(t) - g(t)\,\delta\bigl(P_1(t),P_2(t)\bigr),\\ P_1'(t) &= -\mu_1P_1(t) + b_2h(t)P_2(t) - p_1^0(\tau-t)\,e^{-\mu_1t},\\ P_2'(t) &= -\mu_2P_2(t) + p_1^0(\tau-t)\,e^{-\mu_1t}, \end{aligned}$$

where $p_1^0(\tau-t)e^{-\mu_1t}$ is the contribution of the initial juvenile age distribution that reaches maturity at time $t$, and $P_1(0) = \int_0^\tau p_1^0(a)\,da$. For $t \ge \tau$ the same procedure gives the closed delay system

$$\begin{aligned} R'(t) &= r\Bigl(1 - \frac{R(t)}{K}\Bigr)R(t) - g(t)\,\delta\bigl(P_1(t),P_2(t)\bigr),\\ P_1'(t) &= -\mu_1P_1(t) + b_2h(t)P_2(t) - b_2h(t-\tau)\,e^{-\mu_1\tau}P_2(t-\tau),\\ P_2'(t) &= b_2h(t-\tau)\,e^{-\mu_1\tau}P_2(t-\tau) - \mu_2P_2(t), \end{aligned}$$

where $e^{-\mu_1\tau}$ is the probability of surviving the juvenile stage.

**Histories.** A history on $[0,\tau]$ is a triple $(R, P_1, P_2)$ in $C[0,\tau]^3$, the space of triples of continuous functions on $[0,\tau]$, in which $P_2$ is continuously differentiable on $[0,\tau]$ and $R$ solves the prey equation $R'(t) = r(1 - R(t)/K)R(t) - g(t)\,\delta(P_1(t),P_2(t))$ on $[0,\tau]$. It serves as initial data of the delay system for $t \ge \tau$. A history comes from an initial juvenile age distribution $p_1^0$ when the solution of the system for $t < \tau$ with this $p_1^0$ and with the initial values $R(0)$ and $P_2(0)$ of the history equals the history on $[0,\tau]$.

**Cone of histories.** Let $\mathcal K$ be the cone of $(R, P_1, P_2) \in C[0,\tau]^3$ with $R(0) \ge 0$, $P_2(0) \ge 0$, $t \mapsto P_2(t)e^{\mu_2t}$ nondecreasing on $[0,\tau]$, and $P_1$ determined from $(R, P_2)$ by the variation-of-constants formula

$$P_1(t) = \bigl(P_1(0) + P_2(0)\bigr)e^{-\mu_1t} - P_2(t) + \int_0^t\bigl(b_2h(s) - \mu_2\bigr)P_2(s)\,e^{\mu_1(s-t)}ds + \mu_1\int_0^tP_2(s)\,e^{\mu_1(s-t)}ds,$$

with $P_1(0) = P_2(\tau)e^{\mu_1\tau} - P_2(0) - (\mu_1 - \mu_2)\int_0^\tau P_2(t)e^{\mu_1t}dt$.

**Theorem.** A history on $[0,\tau]$ comes from a nonnegative initial juvenile age distribution $p_1^0 \ge 0$ if and only if it lies in $\mathcal K$ (a history being, as above, a triple with continuously differentiable $P_2$ and with $R$ solving the prey equation on $[0,\tau]$). Histories that come from some $p_1^0 \ge 0$ generate nonnegative solutions of the delay system, whereas arbitrary nonnegative initial functions of a delay equation may produce negative densities.

## Expansion

Along characteristics $t - a = \text{const}$, the age density decays as $e^{-\mu_1a}$. Integrating $\partial_tp + \partial_ap = -\mu p$ over $[0,\tau)$ and $[\tau,\infty)$ turns boundary fluxes at $a = 0$ and $a = \tau$ into the source and maturation terms. For $t < \tau$, the maturation flux is $p_1^0(\tau - t)e^{-\mu_1t} \ge 0$. Requiring this flux to be nonnegative and expressing it through $P_2$ gives the monotonicity of $P_2e^{\mu_2t}$ and the formula for $P_1$, which characterizes $\mathcal K$.

## Sources

- Marcel Mohr, Maria Vittoria Barbarossa, Christina Kuttler, "Predator-Prey Interactions, Age Structures and Delay Equations", arXiv (2013). Section "Analytical Results", Proposition (positivity, cone $\mathcal K$). <https://doi.org/10.48550/arXiv.1308.2532>. Published version: Mathematical Modelling of Natural Phenomena 9(1) (2014), 92–107, <https://doi.org/10.1051/mmnp/20149107>; locators above refer to the arXiv version.
