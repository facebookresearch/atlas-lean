# Durable-good sale to a buyer with an outside option

A seller with zero cost sells one durable good to one buyer in periods $t = 1, 2, \dots$. The buyer privately knows his value $v \in V \subseteq [0,\bar v]$ and the value $w \in W \subseteq [\underline w, \bar w]$ of an outside option, where $\underline w > 0$ and $\bar v, \bar w < \infty$; $(v,w)$ is drawn from a commonly known distribution supported in $V \times W$, possibly with atoms and gaps. In each period the seller posts a price $p_t \ge 0$; the buyer then buys, takes the outside option, or waits, and the game continues only after waiting. All actions are public and mixed strategies are allowed. With common discount factor $\delta \in (0,1)$, buying in period $t$ gives the buyer $\delta^t(v - p_t)$ and the seller $\delta^t p_t$; taking the outside option in period $t$ gives the buyer $\delta^t w$ and the seller $0$; waiting forever gives both $0$.

A *public history* is a finite sequence of consecutive seller and buyer actions starting with the seller's first price. A *perfect Bayesian equilibrium* (PBE) consists of history-contingent prices, history-contingent buyer decisions and updated beliefs about $(v,w)$ such that actions are optimal given beliefs, beliefs follow Bayes' rule whenever possible, including off the equilibrium path, and the seller's own actions, even zero-probability ones, do not change its belief. An equilibrium is *essentially unique* if all equilibria give the same payoffs. Let $u = v - w$ be the buyer's *net value*, $F(u)$ the probability that the net value is strictly below $u$, and suppose the *monopoly price* $p^m \in \arg\max_p p\,(1 - F(p))$ is unique. The *monopoly strategies* have the seller charge $p^m$ in every period and the buyer buy whenever $u \ge p_t$ and otherwise take the outside option. *Monopoly pricing* is the resulting play in which the seller charges $p^m$ in period 1 and the buyer buys if $u \ge p^m$ and otherwise takes the outside option in period 1, so that the game ends in period 1.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Sources

- Simon Board and Marek Pycia, "Outside Options and the Failure of the Coase Conjecture", American Economic Review 104(2) (2014), 656–671, doi:10.1257/aer.104.2.656 (author-hosted copy of the published article: http://www.econ.ucla.edu/sboard/papers/coase.pdf), Section I (model, equilibrium notion, monopoly price).
