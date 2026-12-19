# Single-crossing of indifference curves in the Rothschild–Stiglitz model

At every strictly positive state-contingent wealth bundle in the Rothschild–Stiglitz insurance market, the low-risk type's indifference curve is strictly steeper in the $(W_1, W_2)$ wealth plane than the high-risk type's, allowing an insurer to cream-skim low-risk buyers.

Consider a [Rothschild–Stiglitz insurance economy](rothschild-stiglitz-insurance-economy.md) with $0 < p_L < p_H < 1$ and $u' > 0$.

**Lemma.** At every state-contingent wealth pair $(W_1, W_2) \in (0, \infty)^2$, the marginal rate of substitution of accident-state wealth $W_2$ for no-accident wealth $W_1$ for type $i \in \{L, H\}$ is

$$
\mathrm{MRS}_i(W_1, W_2) = -\left.\frac{dW_2}{dW_1}\right|_{V_i = \text{const}} = \frac{1 - p_i}{p_i} \frac{u'(W_1)}{u'(W_2)}.
$$

Because $0 < p_L < p_H < 1$ implies $\frac{1 - p_L}{p_L} > \frac{1 - p_H}{p_H}$ and $u'(W_1) / u'(W_2) > 0$, we have

$$
\mathrm{MRS}_L(W_1, W_2) > \mathrm{MRS}_H(W_1, W_2) \qquad \text{at every } (W_1, W_2) \in (0, \infty)^2.
$$

Equivalently, high-risk buyers are strictly more willing than low-risk buyers to give up no-accident wealth $W_1$ (pay higher premium) in exchange for additional accident-state wealth $W_2$ (higher coverage).

**Proof sketch.** Implicitly differentiating $(1 - p_i) u(W_1) + p_i u(W_2) = \text{const}$ yields the formula for $\mathrm{MRS}_i$, and $p \mapsto (1 - p)/p = 1/p - 1$ is strictly decreasing on $(0, 1)$.

## Depends on

- [Rothschild–Stiglitz competitive insurance screening model](rothschild-stiglitz-insurance-economy.md)

## Proof depends on

- [Rothschild–Stiglitz competitive insurance screening model](rothschild-stiglitz-insurance-economy.md)

## Sources

- Michael Rothschild and Joseph Stiglitz, "Equilibrium in Competitive Insurance Markets: An Essay on the Economics of Imperfect Information", *The Quarterly Journal of Economics* 90(4):629–649, 1976, [doi:10.2307/1885326](https://doi.org/10.2307/1885326), Section I.6 (p. 635, following Equation (1) and Figure II).
