# HANDY* trajectories satisfy H* and collapse

This page applies the equationless H$^*$ framework to the source's Elite-dominated variant of the HANDY model. The variant tracks wild food, stored food, Commoners and Elites, and its parameters are either constant or time-dependent.

**Setting.** The HANDY model of Motesharrei, Rivas and Kalnay couples a human population, split into Commoners $C$ (who produce wealth) and Elites $E$ (who consume it at a higher rate), to natural resources and accumulated wealth. The concrete model below is the source's Elite-dominated variant of HANDY, which adds a decay rate for stored food and gives both populations the same minimum and maximum per capita change rates. Here $'$ denotes the time derivative, and $B$ denotes total food resources. A purely trajectory-level version (*H$^*$*) of the qualitative model imposes these hypotheses on $X=(B,C,E)$:

- **H$^*_1$** $B,C,E:[0,\infty)\to(0,\infty)$ are continuously differentiable and, if $X$ is bounded, then $\sup_{t\ge0}|X'(t)|<\infty$ and $C'/C$ and $E'/E$ are uniformly continuous;
- **H$^*_2$** for a bounded trajectory there are $\varepsilon_2^*,\delta_2^*>0$ such that $|C'/C|\le\delta_2^*$ implies $E'/E-C'/C>\varepsilon_2^*$;
- **H$_3$** (Elite domination) $E'/E\ge C'/C$ for all $t$;
- **H$_B$** every trajectory is bounded;
- **H$_Z$** (dependence) if $C(t)\to0$ then $E(t)\to0$ as $t\to\infty$.

A trajectory satisfying these is an *H$^*$ trajectory*.

**Theorem.** Every trajectory of the Elite-dominated HANDY model below (with constant or time-dependent parameters) with $B(0),C(0),E(0)>0$, where $B=B_{\mathrm{Env}}+B_{\mathrm{Stor}}$, gives an H$^*$ trajectory $(B,C,E)$; hence $C(t)\to0$ and $E(t)\to0$.

**Elite-dominated HANDY model.** With wild (unharvested) food $B_{\mathrm{Env}}$ and stored food $B_{\mathrm{Stor}}$,

$$B_{\mathrm{Env}}'=\gamma B_{\mathrm{Env}}\Big(1-\frac{B_{\mathrm{Env}}}{\lambda}\Big)-\nu B_{\mathrm{Env}}C,\qquad B_{\mathrm{Stor}}'=\nu B_{\mathrm{Env}}C-\sigma(C+\kappa E)\min\{1,Z\}-\varepsilon B_{\mathrm{Stor}},\qquad C'=G(Z)\,C,\qquad E'=G(\kappa Z)\,E,$$

with $Z=(B_{\mathrm{Stor}}/\rho)/(C+\kappa E)$, the ratio of food supply to food demand, and $G(z)=\xi_1+(\xi_2-\xi_1)\min\{1,z\}$, the per capita change rate. The parameters have these meanings:

- $\lambda$ is the environmental resource capacity, the maximum food resource in the absence of people;
- $\gamma$ is the maximum regeneration rate of environmental food;
- $\nu$ is the harvesting factor;
- $\varepsilon$ is the stored food decay rate;
- $\sigma$ is the food per capita that Commoners need to attain the maximum change rate;
- $\rho^{-1}$ is the maximum rate of stored food distribution;
- $\kappa$ is the inequality factor, so each Elite receives $\kappa$ times as much food as a Commoner;
- $\xi_1$ and $\xi_2$ are the minimum and maximum per capita change rates of people.

Either all parameters are constants with $\lambda,\gamma,\varepsilon,\rho,\nu,\sigma>0$, $\kappa>1$ and $\xi_1<0<\xi_2$, or, more generally (the source's HANDY$^*$ model), $\sigma>0$ and $\xi_1<0<\xi_2$ are constants while $\lambda,\gamma,\varepsilon,\rho,\nu,\kappa$ are bounded $C^1$ functions of $t$ with bounded derivatives, $\inf\lambda,\inf\gamma,\inf\varepsilon,\inf\rho,\inf\nu>0$ and $\inf\kappa>1$. Here $\inf f$ means $\inf_{t\ge0}f(t)$.

## Sources

- Naghmeh Akhavan, James A. Yorke, "Population collapse in Elite-dominated societies: A differential equations model without differential equations", arXiv:1908.02870 (2019), Theorem 6, <https://doi.org/10.48550/arXiv.1908.02870>.
