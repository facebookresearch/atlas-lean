# H trajectories are H* trajectories

This page relates two versions of the qualitative HANDY-type model. In the H model, a trajectory solves a generic system of differential equations. In the equationless H$^*$ model, the hypotheses concern only the functions $B(t)$, $C(t)$ and $E(t)$.

**Setting.** The HANDY model of Motesharrei, Rivas and Kalnay couples a human population, split into Commoners $C$ (who produce wealth) and Elites $E$ (who consume it at a higher rate), to natural resources and accumulated wealth. The analysis replaces its explicit equations by a generic system for total food resources $B$,

$$B'=B\,R_B(B,C,E),\qquad C'=C\,R_C(B,C,E),\qquad E'=E\,R_E(B,C,E),$$

with $B,C,E>0$. Here $'$ denotes the time derivative, and $R_B,R_C,R_E$ are the per capita change rates. They are real functions on $\Omega=\{(B,C,E):B,C,E\ge0\}$ with no explicit formula. The system is subject to qualitative hypotheses:

- **H$_1$** $R_B,R_C,R_E$ are $C^1$ and $(B,C,E)$ is a solution;
- **H$_2$** (mild shortage) $R_E>0$ whenever $R_C=0$;
- **H$_3$** (Elite domination) $E'/E\ge C'/C$ for all $t$;
- **H$_B$** every trajectory is bounded;
- **H$_Z$** (dependence) if $C(t)\to0$ then $E(t)\to0$ as $t\to\infty$.

A trajectory satisfying these is an *H trajectory*. A purely trajectory-level version (*H$^*$*) drops the differential equations. It replaces H$_1$ by H$^*_1$: $B,C,E:[0,\infty)\to(0,\infty)$ are continuously differentiable and, if $X=(B,C,E)$ is bounded, then $\sup_{t\ge0}|X'(t)|<\infty$ and $C'/C$ and $E'/E$ are uniformly continuous. It replaces H$_2$ by H$^*_2$: for a bounded trajectory there are $\varepsilon_2^*,\delta_2^*>0$ such that $|C'/C|\le\delta_2^*$ implies $E'/E-C'/C>\varepsilon_2^*$. A trajectory $(B,C,E)$ that satisfies H$^*_1$, H$^*_2$, H$_3$, H$_B$ and H$_Z$ is an *H$^*$ trajectory*.

**Proposition.** Every H trajectory is an H$^*$ trajectory.

## Sources

- Naghmeh Akhavan, James A. Yorke, "Population collapse in Elite-dominated societies: A differential equations model without differential equations", arXiv:1908.02870 (2019), Proposition 4, <https://doi.org/10.48550/arXiv.1908.02870>.
