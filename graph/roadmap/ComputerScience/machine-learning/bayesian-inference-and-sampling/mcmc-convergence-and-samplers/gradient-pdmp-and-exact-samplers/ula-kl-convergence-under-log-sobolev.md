# Vempala-Wibisono theorem: convergence of the unadjusted Langevin algorithm under a log-Sobolev inequality

If the target satisfies a log-Sobolev inequality and has Lipschitz score, the unadjusted Langevin algorithm converges in relative entropy up to a bias proportional to the step size, with no convexity assumption.

**Theorem (Vempala–Wibisono).** Let $\pi$ be a probability density on $\mathbb{R}^d$ satisfying the log-Sobolev inequality with constant $\alpha>0$,

$$
\operatorname{KL}(\rho\,\|\,\pi)\le\frac{1}{2\alpha}\int\Bigl|\nabla\log\frac{\rho}{\pi}\Bigr|^2d\rho\qquad\text{for all smooth densities }\rho,
$$

and suppose $\nabla\log\pi$ is $L$-Lipschitz. Let $\rho_k$ be the law of the $k$-th iterate of the unadjusted Langevin algorithm $x_{k+1}=x_k+\varepsilon\nabla\log\pi(x_k)+\sqrt{2\varepsilon}\,z_k$, with $z_k$ i.i.d. $N(0,I_d)$ independent of $x_0$ and step $0<\varepsilon\le\alpha/(4L^2)$ and $\operatorname{KL}(\rho_0\|\pi)<\infty$. Then for all $k\ge0$

$$
\operatorname{KL}(\rho_k\,\|\,\pi)\le e^{-\alpha\varepsilon k}\operatorname{KL}(\rho_0\,\|\,\pi)+\frac{8\varepsilon dL^2}{\alpha}.
$$

Let $0<\delta\le1$, so that the step chosen below respects the cap $\alpha/(4L^2)$. If $\operatorname{KL}(\rho_0\|\pi)\le\delta$, no iteration is needed. Otherwise $\operatorname{KL}(\rho_k\|\pi)\le\delta$ after $k=O\bigl(\frac{L^2d}{\alpha^2\delta}\log\frac{2\operatorname{KL}(\rho_0\|\pi)}{\delta}\bigr)$ iterations with $\varepsilon\asymp\alpha\delta/(L^2d)$.

## Expansion

Interpolate one ULA step by the stochastic process $x_t=x_0+t\nabla\log\pi(x_0)+\sqrt2B_t$, $t\in[0,\varepsilon]$, and derive the Fokker–Planck equation for its law with a drift error term. Compute $\frac{d}{dt}\operatorname{KL}(\rho_t\|\pi)$, bound the error term by $L^2$ times second moments using Lipschitz continuity, and use the log-Sobolev inequality to obtain a differential inequality. Integrate over one step and iterate, keeping track of the bias.

## Depends on

- [One step of the Langevin Monte Carlo algorithm, on laws](../../langevin-monte-carlo/lmc-step.md)
- [Logarithmic Sobolev inequality](../../../../../Probability/concentration-inequalities/transport-cost-inequalities/satisfies-log-sobolev.md)

## Proof depends on

- [One step of the Langevin Monte Carlo algorithm, on laws](../../langevin-monte-carlo/lmc-step.md)
- [Logarithmic Sobolev inequality](../../../../../Probability/concentration-inequalities/transport-cost-inequalities/satisfies-log-sobolev.md)

## Sources

- S. Vempala and A. Wibisono, *Rapid convergence of the unadjusted Langevin algorithm: isoperimetry suffices*, Advances in Neural Information Processing Systems 32 (NeurIPS 2019), Theorem 1, [https://proceedings.neurips.cc/paper/2019/hash/65a99bb7a3115fdede20da98b08a370f-Abstract.html](https://proceedings.neurips.cc/paper/2019/hash/65a99bb7a3115fdede20da98b08a370f-Abstract.html).
