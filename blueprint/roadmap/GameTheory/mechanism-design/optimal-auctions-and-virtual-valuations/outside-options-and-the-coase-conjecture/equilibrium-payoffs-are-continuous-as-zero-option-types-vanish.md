# Equilibrium payoffs are continuous as zero-option types vanish

In the [discretized durable-good game](discretized-durable-good-game-and-quasi-perfect-bayesian-equilibrium.md), let $G_\alpha \to G_0$ in distribution as $\alpha \to 0$, where $G_0$ has support in $[0, \bar v] \times [\underline w, \bar w]$ for some $\underline w > 0$ and a unique static monopoly price, while $G_\alpha$ may put mass on the outside option $0$. If $p_0$ is small enough, then along every family of perfect Bayesian equilibria under $G_\alpha$ the payoffs of the seller and of every buyer type converge, as $\alpha \to 0$, to the unique perfect Bayesian equilibrium payoff profile under $G_0$. So a few types without an outside option change the seller's profit only a little. That perfect Bayesian equilibria exist under every $G_\alpha$ is a cited result (Fudenberg and Levine 1983, Theorem 6.1), an external prerequisite; the convergence statement concerns every family of equilibria and does not use it. This upper hemicontinuity is not a general property of perfect Bayesian equilibrium: in Spence's signaling model separating payoffs jump as the mass of low types shrinks to zero.

## Proof sketch

*Compactness.* Prices above $\bar v + p_0$ are never accepted, so restrict them to the finite grid $\Gamma = \{k p_0 : k \le \lfloor \bar v/p_0 \rfloor + 1\}$; then there are countably many public histories, and at each one the seller's lottery over $\Gamma$, each of the finitely many types' lottery over buy, wait and exit, and the belief over the finite set $V \times W$ lie in a closed bounded subset of a Euclidean space, which is compact by the Heine–Borel theorem and hence sequentially compact. Enumerate the histories; from any sequence of strategy-belief profiles extract successively a subsequence converging at the first history, then at the second, and take the diagonal subsequence, which converges at every history, that is, in the product topology.

*Continuity of payoffs.* Per-period payoffs are bounded by $M = \max\{\bar v, \bar w\} + p_0$, so the expected payoff of each player from any history differs by at most $\delta^T M/(1 - \delta)$ from its truncation after $T$ periods, and the truncation is a polynomial in the finitely many coordinates of the profile at histories shorter than $T$. Hence every continuation payoff is a uniform limit of continuous functions of the profile, so continuous.

*Limits of equilibria are quasi-equilibria.* Let PBE profiles $(\sigma^\alpha, \lambda^\alpha)$ converge to $(\sigma^0, \lambda^0)$. If a strategy is optimal at a history against $(\sigma^\alpha, \lambda^\alpha)$ for every $\alpha$, the inequality between its continuation payoff and that of any alternative passes to the limit by continuity, so $\sigma^0$ is optimal at every history given $\lambda^0$. The initial belief converges to $G_0$, because convergence in distribution on the finite set $V \times W$ gives convergence of each point mass. Seller actions never move beliefs, and at a buyer action $a$ at $h \in H(\sigma^0, \lambda^0)$ the denominator $\sum \lambda^0(h)(v,w)\,\sigma^0_{v,w}(h)(a)$ is positive, so the Bayes quotients under $(\sigma^\alpha, \lambda^\alpha)$ converge to the Bayes quotient under the limit. Hence the limit is a quasi-PBE under $G_0$, and by the quasi-equilibrium result its payoffs are the unique payoffs $\Pi^*$; by continuity the payoffs along the sequence converge to $\Pi^*$.

*Conclusion.* If payoffs along some family of PBE did not converge to $\Pi^*$, a sequence $\alpha_n \to 0$ would keep them outside a neighbourhood of $\Pi^*$; a convergent subsequence of its profiles, which exists by compactness, contradicts the previous step.

## Depends on

- [Discretized durable-good game and quasi-perfect Bayesian equilibrium](discretized-durable-good-game-and-quasi-perfect-bayesian-equilibrium.md)

## Proof depends on

- [Monopoly pricing is the essentially unique quasi-equilibrium](monopoly-pricing-is-the-essentially-unique-quasi-equilibrium.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md)
- [In a pseudometrizable space, compact sets are exactly the sequentially compact sets](../../../../Topology/topological-spaces/compact-iff-sequentially-compact.md)

## Sources

- Simon Board and Marek Pycia, "Outside Options and the Failure of the Coase Conjecture", American Economic Review 104(2) (2014), 656–671, doi:10.1257/aer.104.2.656 (author-hosted copy of the published article: http://www.econ.ucla.edu/sboard/papers/coase.pdf), Section I.B, Proposition 2 (p. 663), and Appendix B, its proof (pp. 668–670).
