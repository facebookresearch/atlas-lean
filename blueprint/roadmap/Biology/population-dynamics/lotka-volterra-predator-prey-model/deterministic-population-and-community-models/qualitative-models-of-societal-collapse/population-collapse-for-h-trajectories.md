# Population collapse for H* trajectories

This page asks what happens in the long run to Commoners and Elites in an Elite-dominated society. The society is described only by qualitative hypotheses on the functions $B(t)$, $C(t)$ and $E(t)$, with no differential equations.

**Setting.** The HANDY model of Motesharrei, Rivas and Kalnay couples a human population, split into Commoners $C$ (who produce wealth) and Elites $E$ (who consume it at a higher rate), to natural resources and accumulated wealth. Here $B$ denotes total food resources, and $'$ denotes the time derivative. A purely trajectory-level version (*H$^*$*) of the model uses no differential equations. It imposes these hypotheses on $X=(B,C,E)$:

- **H$^*_1$** $B,C,E:[0,\infty)\to(0,\infty)$ are continuously differentiable and, if $X$ is bounded, then $\sup_{t\ge0}|X'(t)|<\infty$ and $C'/C$ and $E'/E$ are uniformly continuous;
- **H$^*_2$** for a bounded trajectory there are $\varepsilon_2^*,\delta_2^*>0$ such that $|C'/C|\le\delta_2^*$ implies $E'/E-C'/C>\varepsilon_2^*$;
- **H$_3$** (Elite domination) $E'/E\ge C'/C$ for all $t$;
- **H$_B$** every trajectory is bounded;
- **H$_Z$** (dependence) if $C(t)\to0$ then $E(t)\to0$ as $t\to\infty$.

A trajectory satisfying these is an *H$^*$ trajectory*.

**Theorem.** (Population collapse) For every H$^*$ trajectory, $C(t)\to0$ and $E(t)\to0$ as $t\to\infty$.

## Expansion

H$_3$ says that $\log(E/C)$ is nondecreasing, so the Elite fraction never declines. H$^*_2$ says that whenever Commoners are nearly stationary, the ratio $E/C$ grows at a definite rate $\varepsilon_2^*$. If $C'/C$ stayed away from zero for all large $t$, it would keep one sign by continuity, so $C$ would tend to infinity, which boundedness excludes, or to $0$, in which case H$_Z$ already gives collapse. Otherwise $|C'/C|\le\delta_2^*/2$ recurs at arbitrarily large times; by uniform continuity each such time starts an interval of fixed length on which $|C'/C|\le\delta_2^*$, so by H$^*_2$ the ratio $E/C$ gains a fixed increment there, and summing these gains (with $E/C$ nondecreasing in between by H$_3$) forces $E/C\to\infty$. Boundedness of $E$ then yields $C\to0$, and H$_Z$ gives $E\to0$. The point is structural: collapse follows from Elite domination plus dependence on Commoners' labor, not from the particular functional forms of HANDY.

## Sources

- Naghmeh Akhavan, James A. Yorke, "Population collapse in Elite-dominated societies: A differential equations model without differential equations", arXiv:1908.02870 (2019), Theorem 3, <https://doi.org/10.48550/arXiv.1908.02870>.
