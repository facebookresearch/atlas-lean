# Discretized durable-good game and quasi-perfect Bayesian equilibrium

The *discretized durable-good game* is the [durable-good sale to a buyer with an outside option](durable-good-sale-to-a-buyer-with-an-outside-option.md) with finite sets $V \subseteq [0, \bar v]$ of values and $W \subseteq [0, \bar w]$ of outside options, where an outside option of $0$ is now allowed, and prices restricted to the grid $\{k p_0 : k = 0, 1, 2, \dots\}$ for a lowest monetary unit $p_0 > 0$. For a distribution $G_\alpha$ of $(v, w)$, in a perfect Bayesian equilibrium the seller's beliefs put positive probability only on types in the support of $G_\alpha$.

For a profile $\sigma$ of strategies (the seller's $\sigma_s(h)$ and type $(v, w)$'s $\sigma_{v,w}(h)$, lotteries over actions) and beliefs $\lambda(h)$ over types, let $H = H(\sigma, \lambda)$ be the smallest set of public histories that contains the empty history, contains $(h, a)$ whenever $h \in H$ and $a$ is a seller action, and contains $(h, a)$ for a buyer action $a$ at $h \in H$ exactly when $\sum_{(v,w)} \lambda(h)(v,w)\, \sigma_{v,w}(h)(a) > 0$. So $H$ allows deviations by the seller but no buyer action outside the support of the buyer's strategies. A *quasi-perfect Bayesian equilibrium* (quasi-PBE) is a profile in which the buyer's strategies are optimal given beliefs at every history, the seller's strategy is optimal given beliefs, and beliefs follow Bayes' rule at the histories in $H$; outside $H$ the seller's belief may put positive probability on any type in $V \times W$. Every PBE is a quasi-PBE, and in a one-period game the two coincide.

When the type distribution $G_0$ has outside options bounded below by $\underline w > 0$ and $p^*$ maximizes $p\,(1 - F_0(p))$ on the price grid, with $F_0(p)$ the mass of net values $v - w$ strictly below $p$, a unique static monopoly price requires $p^*$ off the grid of net values: an atom of mass $m$ at $p^*$ with $p_0 \le m p^*$ would make both $p^*$ and $p^* - p_0$ monopoly prices.

## Depends on

- [Durable-good sale to a buyer with an outside option](durable-good-sale-to-a-buyer-with-an-outside-option.md)

## Proof depends on

None.

## Sources

- Simon Board and Marek Pycia, "Outside Options and the Failure of the Coase Conjecture", American Economic Review 104(2) (2014), 656–671, doi:10.1257/aer.104.2.656 (author-hosted copy of the published article: http://www.econ.ucla.edu/sboard/papers/coase.pdf), Section I.B, the discretized model (pp. 662–663) and footnote 8; Appendix A, the set $H$ and quasi-PBE (pp. 666–667).
