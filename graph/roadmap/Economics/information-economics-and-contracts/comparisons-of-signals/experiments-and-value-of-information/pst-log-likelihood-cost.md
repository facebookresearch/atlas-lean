# Pomatto–Strack–Tamuz log-likelihood-ratio cost

Information costs that respect the Blackwell order, add up over independent experiments and scale linearly under dilution are exactly weighted sums of Kullback–Leibler divergences between the signal distributions of pairs of states.

**Setting.** A finite state set $\Theta$. An experiment is $\mu=(\mu_\theta)_{\theta\in\Theta}$, mutually absolutely continuous signal laws with finite moments of log-likelihood ratios. A cost $C$ is required to be Blackwell monotone, additive, $C(\mu\otimes\nu)=C(\mu)+C(\nu)$, linear in dilution, $C(\alpha\cdot\mu)=\alpha C(\mu)$ for $\alpha\in[0,1]$ where $\alpha\cdot\mu$ draws a public, state-independent Bernoulli flag, runs $\mu$ when the flag is one, and sends a distinct uninformative symbol otherwise; the flag is observable from the signal. Impose continuity in the paper's experiment topology.

**Theorem (Pomatto, Strack and Tamuz 2023).** $C$ satisfies these axioms iff there are coefficients $\beta_{\theta\theta'}\ge0$ such that

$$
C(\mu)=\sum_{\theta\ne\theta'}\beta_{\theta\theta'}\int\log\frac{d\mu_\theta}{d\mu_{\theta'}}\,d\mu_\theta=\sum_{\theta\ne\theta'}\beta_{\theta\theta'}D_{\mathrm{KL}}(\mu_\theta\,\|\,\mu_{\theta'}).
$$

## Expansion

- Additivity and dilution linearity make $C$ a linear functional of the joint distribution of log-likelihood ratios that is additive under convolution.
- A Cauchy-type functional equation on cumulants with Blackwell monotonicity forces dependence only on first moments.
- Nonnegativity of coefficients follows from monotonicity tested on binary experiments.

## Depends on

- [Signal on a finite state space](../signal.md)

## Proof depends on

None.

## Sources

- [Pomatto, L., Strack, P. and Tamuz, O. (2023). The Cost of Information: The Case of Constant Marginal Costs. American Economic Review 113, 1360–1393](https://doi.org/10.1257/aer.20190185)
