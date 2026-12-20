# Discrete-time utility maximization with utility on the whole real line

Let $(\Omega, \mathcal F, P)$ be a probability space with a filtration $(\mathcal F_t)_{0 \le t \le T}$, $T \in \mathbb N$, such that $\mathcal F_0$ contains the $P$-null sets, and let $(S_t)_{0 \le t \le T}$ be an adapted $\mathbb R^d$-valued process of discounted prices, with no boundedness or integrability assumption. Write $\Xi_t$ for the $\mathcal F_t$-measurable $\mathbb R^d$-valued random variables. A strategy is any predictable process $\varphi = (\varphi_t)_{1 \le t \le T}$, $\varphi_t \in \Xi_{t-1}$, with no admissibility bound; $\Phi$ is the set of all strategies. From initial capital $c \in \mathbb R$ its value is

$$V^{c,\varphi}_t = c + \sum_{i=1}^t \langle \varphi_i, S_i - S_{i-1} \rangle.$$

Let $U : \mathbb R \to \mathbb R$ be concave and nondecreasing. Let $\Phi(U, c)$ be the set of $\varphi \in \Phi$ for which $E\, U(V^{c,\varphi}_T)$ is well defined (not of the form $\infty - \infty$), and

$$u(c) = \sup_{\varphi \in \Phi(U, c)} E\, U(V^{c,\varphi}_T).$$

The following conditions are used.

- **No arbitrage (NA):** for every $\varphi \in \Phi$, $V^{0,\varphi}_T \ge 0$ a.s. implies $V^{0,\varphi}_T = 0$ a.s.
- **Finite dynamic-programming values:** the random functions $U_T(x) = U(x)$ and, for $t = T-1, \dots, 0$,

    $$U_t(x) = \operatorname{ess\,sup}_{\xi \in \Xi_t} E[U_{t+1}(x + \langle \xi, S_{t+1} - S_t \rangle) \mid \mathcal F_t]$$

    are well defined and almost surely finite for every $x \in \mathbb R$, and $E\, U_0(x) < \infty$ for every $x$.

- **Asymptotic elasticity at $+\infty$:** $U(0) = 0$ and there are $\tilde x > 0$ and $0 < \gamma < 1$ with $U(\lambda x) \le \lambda^\gamma U(x)$ for all $x \ge \tilde x$ and $\lambda \ge 1$.


## Depends on

- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Predictable sequence](../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/predictable-sequence.md)
- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- M. Rásonyi and Ł. Stettner, "On utility maximization in discrete-time financial market models", *The Annals of Applied Probability* 15(2):1367–1395, 2005, <https://doi.org/10.1214/105051605000000089>: Section 2 (setting, Assumption 2.1, condition (2), Assumption 2.3, the set $\Phi(U, c)$).
