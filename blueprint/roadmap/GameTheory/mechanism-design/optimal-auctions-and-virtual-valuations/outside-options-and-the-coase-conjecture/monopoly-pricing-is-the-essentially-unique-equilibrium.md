# Monopoly pricing is the essentially unique equilibrium

In the durable-good game in which the buyer privately knows his value $v \in [0,\bar v]$ and an outside option $w \in [\underline w, \bar w]$ with $\underline w > 0$, and the monopoly price $p^m \in \arg\max_p p\,(1 - F(p))$ for the net value $v - w$ is unique, the monopoly strategies (the seller charges $p^m$ in every period; the buyer buys if $v - w \ge p$ and otherwise takes the outside option) form a perfect Bayesian equilibrium, and this equilibrium is essentially unique: every perfect Bayesian equilibrium gives the same payoffs. In every perfect Bayesian equilibrium, whatever first-period price is posted, the buyer buys or takes the outside option in period 1. In particular the Coase conjecture fails: on the equilibrium path the game ends in period 1 at the price $p^m$, and the seller earns the profit it would earn with commitment. Essential uniqueness does not pin down prices off the equilibrium path.

## Proof sketch

The monopoly strategies are mutually best responses. For uniqueness, if some first-period price led a positive mass of types to wait, the waiting types with net value close to the lowest waiting net value $\underline u$ would face future prices at least $\underline u$ by the lemma, so waiting would give them at most $\delta^{t-1}(w + \epsilon) \le w$, and they would leave at once instead. With no delay after any price, the buyer buys if $v - p_1 > w$ and leaves if $v - p_1 < w$, so the seller's problem is $\max_{p_1} p_1(1 - F(p_1))$.

## Depends on

- [Durable-good sale to a buyer with an outside option](durable-good-sale-to-a-buyer-with-an-outside-option.md)

## Proof depends on

- [Prices never fall to the lowest net value](prices-never-fall-to-the-lowest-net-value.md)

## Sources

- Simon Board and Marek Pycia, "Outside Options and the Failure of the Coase Conjecture", American Economic Review 104(2) (2014), 656–671, doi:10.1257/aer.104.2.656, Section I, Proposition 1 and its proof.
