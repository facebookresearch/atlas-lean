# Gaussian Thompson sampling with a fixed scale

In a contextual bandit with a shared linear payoff parameter, fix $0<\epsilon<1$ and $0<\delta<1$.
For dimension $d$ and conditional sub-Gaussian parameter $R$, use the same scale in every round:

$$
v=R\sqrt{\frac{24d}{\epsilon}\ln\frac{1}{\delta}}.
$$

Write $x_s=b_{a(s)}(s)$ for the context selected in round $s$ and $r_s=r_{a(s)}(s)$ for its observed reward.
Before the choice in round $t$, form

$$
B(t)=I_d+\sum_{s=1}^{t-1}x_s x_s^\top,\qquad
f(t)=\sum_{s=1}^{t-1}x_s r_s,\qquad
\hat\mu(t)=B(t)^{-1}f(t).
$$

Thus $B(1)$ is the identity and $f(1)=\hat\mu(1)=0$. Given $\mathcal F_{t-1}$, the history and current contexts,
draw one vector using fresh randomness:

$$
\tilde\mu(t)\sim\mathcal N\bigl(\hat\mu(t),v^2 B(t)^{-1}\bigr).
$$

Under the conditional law given $\mathcal F_{t-1}$, the pair consisting of the draw $\tilde\mu(t)$ and any
randomness used to break ties is independent of the reward vector $(r_1(t),\ldots,r_N(t))$. The rewards need not
be independent of one another.

Choose an arm $a(t)$ maximizing $\theta_i(t)=b_i(t)^\top\tilde\mu(t)$ over $1\le i\le N$, using that same draw
for all arms. Observe $r_t$ and include $(x_t,r_t)$ in the next update. The Gaussian law specifies the draw,
not the distribution of the rewards.

## Depends on

- [Contextual bandits with a shared linear payoff parameter](shared-parameter-contextual-bandit.md)
- [Gram matrix of the actions](../../multi-armed-bandits/linear-bandits/elliptical-gram.md)
- [Multivariate normal distribution](../../../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)
- [Regular conditional distribution (kernel form)](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Independence of σ-fields, random variables and events](../../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Sum over a finite set](../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

None.

## Sources

- S. Agrawal and N. Goyal, [*Thompson Sampling for Contextual Bandits with Linear Payoffs*](https://proceedings.mlr.press/v28/agrawal13.pdf), ICML 2013, PMLR 28(3), §2.2, Algorithm 1 and the preceding formulas (p. 129), §2.3, Theorem 1 (p. 130, parameter ranges) and §3.2, Definitions 1 and 3 (p. 132, score and scale).
- S. Agrawal and N. Goyal, [supplement to *Thompson Sampling for Contextual Bandits with Linear Payoffs*](https://proceedings.mlr.press/v28/agrawal13-supp.pdf), ICML 2013, Appendix A.3 (PDF p. 1). The fresh randomness convention makes explicit how Algorithm 1 is sampled here: A.3 conditions the noise of the chosen arm on information that already includes $a(t)$.
