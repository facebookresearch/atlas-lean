# Prices stay near the lowest net value in quasi-equilibria

In the [discretized durable-good game](discretized-durable-good-game-and-quasi-perfect-bayesian-equilibrium.md), suppose the price unit $p_0$ is small enough. In every quasi-perfect Bayesian equilibrium, if at some history in $H$ the seller believes that the buyer's net value is at least $\underline u$, then every price the seller charges at that history is at least $\underline u - p_0$.

## Depends on

- [Discretized durable-good game and quasi-perfect Bayesian equilibrium](discretized-durable-good-game-and-quasi-perfect-bayesian-equilibrium.md)

## Proof depends on

- [Prices never fall to the lowest net value](prices-never-fall-to-the-lowest-net-value.md)

## Expansion

The source says the proof is similar to that of the lemma that prices never fall to the lowest net value. A good expansion

- defines $\Delta = \sup_{h \in H}(\underline u(h) - \underline p(h) - p_0)$, with $\underline p(h)$ the lowest price charged at $h$, and assumes $\Delta > 0$;
- shows that at a history $h_t$ where $\Delta$ is nearly attained every price at most $\underline p(h_t) + p_0 + \epsilon\Delta$ makes the buyer buy at once, so that a grid price exists to which the seller can profitably deviate;
- proves that buying at once beats buying later by using that the histories reached after the seller's deviation, with buyers following their strategies, stay in $H$, where Bayes' rule applies; and
- states the bound on $p_0$ the argument needs, including $p_0 \le \frac{1 - \delta}{\delta}\underline w$.

The delay step, for $\epsilon < (1 - \delta)/2$: take $h_t$ with $\underline u(h_t) - \underline p(h_t) - p_0 > (1 - \epsilon)\Delta$ and a price $p \le \underline p(h_t) + p_0 + \epsilon\Delta$, and let a type with net value $u$ and value $v = u + w$ wait until $h_s$, where it gets at most $\delta(v - \underline p(h_s))$. By Bayes' rule $u \ge \underline u(h_s) \ge \underline u(h_t)$, and the definition of $\Delta$ gives $\underline p(h_s) \ge \underline u(h_s) - p_0 - \Delta$ $\ge \underline u(h_t) - p_0 - \Delta$, so

$$
p - \delta\,\underline p(h_s) \le (1 - \delta)\underline u(h_t) + \delta p_0 - (1 - 2\epsilon - \delta)\Delta,
$$

while $(1 - \delta)v \ge (1 - \delta)(\underline u(h_t) + \underline w)$. Since $(1 - 2\epsilon - \delta)\Delta > 0$, the bound $\delta p_0 \le (1 - \delta)\underline w$ gives $(1 - \delta)v > p - \delta\,\underline p(h_s)$, that is $v - p > \delta(v - \underline p(h_s))$, so the type prefers to buy at $h_t$; the case $\delta p_0 = (1 - \delta)\underline w$ is covered by the positive term.

## Sources

- Simon Board and Marek Pycia, "Outside Options and the Failure of the Coase Conjecture", American Economic Review 104(2) (2014), 656–671, doi:10.1257/aer.104.2.656 (author-hosted copy of the published article: http://www.econ.ucla.edu/sboard/papers/coase.pdf), Appendix A, Lemma 1* and the outline of its proof (pp. 667–668).
