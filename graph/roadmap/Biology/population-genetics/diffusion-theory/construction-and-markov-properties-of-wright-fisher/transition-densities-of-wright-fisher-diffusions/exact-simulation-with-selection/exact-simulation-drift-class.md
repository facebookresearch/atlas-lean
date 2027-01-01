# Drifts for exact rejection sampling of the Wright–Fisher diffusion

Fix a horizon $T > 0$ and a starting frequency $x_0 \in [0, 1]$. For a Borel drift $b : [0, 1] \to \mathbb{R}$, consider the Wright–Fisher equation

$$dX_t = b(X_t)\,dt + \sqrt{X_t(1 - X_t)}\,dB_t, \qquad X_0 = x_0, \qquad 0 \le t \le T,$$

with $b$ and $\sqrt{x(1 - x)}$ extended by $0$ outside $[0, 1]$. When it has a $[0, 1]$-valued [weak solution](../../../../../../Probability/stochastic-calculus/stochastic-differential-equations/weak-solution-of-a-scalar-ito-equation.md) and all such solutions give the path $(X_t)_{0 \le t \le T}$ the same law on $C([0, T], [0, 1])$, write $\mathrm{WF}_{b,x_0}$ for that law. For $\theta_1, \theta_2 > 0$ the neutral drift with two-way mutation is

$$\alpha(x) = \frac12\bigl[\theta_1(1 - x) - \theta_2 x\bigr].$$

A drift $\gamma : [0, 1] \to \mathbb{R}$ is in the class $\mathcal{WF}$ when there are $\theta_1, \theta_2 > 0$ for which, with this $\alpha$, the following four conditions hold.

1. (WF1) The laws $\mathrm{WF}_{\alpha,x_0}$ and $\mathrm{WF}_{\gamma,x_0}$ are defined, and $\mathrm{WF}_{\gamma,x_0}$ has a density with respect to $\mathrm{WF}_{\alpha,x_0}$, namely

    $$\frac{d\mathrm{WF}_{\gamma,x_0}}{d\mathrm{WF}_{\alpha,x_0}}(X) = \exp\Bigl\{\int_0^T \frac{\gamma(X_t) - \alpha(X_t)}{X_t(1 - X_t)}\,dX_t - \frac12\int_0^T \frac{\gamma(X_t)^2 - \alpha(X_t)^2}{X_t(1 - X_t)}\,dt\Bigr\},$$

    where the first integral is the integral with respect to the coordinate process $X$, a continuous semimartingale under $\mathrm{WF}_{\alpha,x_0}$: with $H_t = (\gamma(X_t) - \alpha(X_t))/(X_t(1 - X_t))$, it is $\int_0^T H_t\,\alpha(X_t)\,dt$ plus the [stochastic integral](../../../../../../Probability/stochastic-calculus/it-integral/stochastic-integral-against-continuous-local-mar.md) of $H$ against the continuous local martingale $M_t = X_t - x_0 - \int_0^t \alpha(X_s)\,ds$.
2. (WF2) $\gamma$ has a continuous derivative $\gamma'$ on the open interval $(0, 1)$.
3. (WF3) The function

    $$\tilde\phi(x) = \frac12\Bigl[\frac{\gamma(x)^2 - \alpha(x)^2}{x(1 - x)} + \gamma'(x) - \alpha'(x) - \bigl(\gamma(x) - \alpha(x)\bigr)\frac{1 - 2x}{x(1 - x)}\Bigr], \qquad 0 < x < 1,$$

    is bounded: there are real constants $\tilde\phi^-$ and $\tilde\phi^+$ with $\tilde\phi^- \le \tilde\phi(x) \le \tilde\phi^+$ for all $0 < x < 1$.
4. (WF4) For every $0 < x < 1$ the function $z \mapsto (\gamma(z) - \alpha(z))/(z(1 - z))$ is Lebesgue integrable on $(0, x)$, and its integral

    $$\tilde A(x) = \int_0^x \frac{\gamma(z) - \alpha(z)}{z(1 - z)}\,dz$$

    satisfies $\tilde A(x) \le \tilde A^+$ for all such $x$, for some real constant $\tilde A^+$.

The functions $\tilde\phi$ and $\tilde A$ and the constants $\tilde\phi^\pm$ and $\tilde A^+$ depend on the chosen $\theta_1, \theta_2$; a statement about a drift in $\mathcal{WF}$ fixes one such choice.

## Depends on

- [Weak solution of a scalar Itô equation](../../../../../../Probability/stochastic-calculus/stochastic-differential-equations/weak-solution-of-a-scalar-ito-equation.md), for the laws $\mathrm{WF}_{b,x_0}$
- [Stochastic integral against a continuous local martingale](../../../../../../Probability/stochastic-calculus/it-integral/stochastic-integral-against-continuous-local-mar.md), for the stochastic integral in (WF1)

## Proof depends on

None (definition).

## Sources

- P. A. Jenkins and D. Spanò, Exact simulation of the Wright–Fisher diffusion, Ann. Appl. Probab. 27 (2017), 1478–1509, <https://doi.org/10.1214/16-AAP1236> (not read; unverified); read in arXiv:1506.06998v4, <https://arxiv.org/abs/1506.06998v4>: equation (1), p. 1, for the equation; equation (3), p. 3, for the neutral drift with $\theta_1, \theta_2 > 0$; §5.2, conditions (WF1)–(WF4) with equation (23), p. 20. The source writes $\mathrm{WF}_{\gamma,x_0}$ for the law of the solution of (1) and refers to Pardoux (2009, Ch. 4) (not read; unverified) for uniqueness of weak solutions of (1) (the remark after (WF4), p. 20). The definition above makes the existence and uniqueness in law of the solutions explicit as part of (WF1).
