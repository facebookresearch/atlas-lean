# Monotone decision rules are implementable under pure adverse selection

In [the orthogonalized dynamic contracting model](orthogonalized-dynamic-contracting-model.md), suppose:

1. **Markov types with ordered transitions.** For each $t$, $\theta_t$ has c.d.f. $G_t(\cdot \mid \theta_{t-1})$ on $\Theta_t$ depending only on $\theta_{t-1}$ (and $G_0$ on $\Theta_0$), and $G_t(\cdot \mid \theta_{t-1}) \ge G_t(\cdot \mid \hat\theta_{t-1})$ whenever $\theta_{t-1} \le \hat\theta_{t-1}$.
2. **Separable, monotone, single-crossing payoff.** The signals do not enter the payoff, and

    $$
    \tilde u(\theta^T, a^T, x^T) = \sum_{t=0}^T \tilde u_t(\theta_t, a_t, x^t)
    $$

    with each $\tilde u_t$ continuously differentiable, strictly increasing in $\theta_t$, and

    $$
    \partial_{\theta_t} \tilde u_t(\theta_t, a_t, x^t) \ge \partial_{\theta_t} \tilde u_t(\theta_t, a_t, \hat x^t)
    $$

    whenever $x^t \ge \hat x^t$ componentwise.

3. **Bounds.** There is $K$ with $|\partial_{\theta_t} \tilde u_t| < K$ and $|\partial_{a_t} \tilde u_t| < K$ for $t = 1, \dots, T$, and $\partial_{\theta_t} G_t(\theta_t \mid \theta_{t-1}) < K$ and $|\partial_{\theta_{t-1}} G_t(\theta_t \mid \theta_{t-1})| < K$ for $t = 1, \dots, T$.
4. **Pure adverse selection.** $\partial_{a_t} \tilde u_t \equiv 0$ for every $t$, and the distribution of each signal $s_t$ does not depend on $f_t(\theta_t, a_t)$.

Then every decision rule $\tilde x = (\tilde x_t)_{t=0}^T$ with each $\tilde x_t : \Theta^t \to X_t$ increasing (componentwise) is implementable: the decision rule $x_t(\varepsilon^t, s^t) = \tilde x_t(\psi^t(\varepsilon^t))$ of the orthogonalized model is implementable.

## Depends on

- [The orthogonalized dynamic contracting model](orthogonalized-dynamic-contracting-model.md)

## Proof depends on

None.

## Sources

- P. Eső and B. Szentes, "Dynamic contracting: An irrelevance theorem", *Theoretical Economics* 12(1) (2017), 109–139, <https://doi.org/10.3982/te2127>: Section 4, Assumptions 1 and 2 (pp. 121–122) and Proposition 2 (p. 122), with Assumption 0(i)–(ii) (p. 115); proof in the supplementary Appendix B, pp. 1–7 of the supplement (<http://econtheory.org/supp/2127/supplement.pdf>). The source states that Proposition 2 also follows from Theorem 2 of Pavan, Segal and Toikka (2014). Read in the published version and the official supplement (open access).
