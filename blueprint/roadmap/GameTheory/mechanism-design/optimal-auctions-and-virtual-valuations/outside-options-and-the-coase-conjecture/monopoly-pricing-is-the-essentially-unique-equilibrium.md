# Monopoly pricing is the essentially unique equilibrium

In the durable-good game in which the buyer privately knows his value $v \in V \subseteq [0,\bar v]$ and an outside option $w \in W \subseteq [\underline w, \bar w]$ with $\underline w > 0$, and the monopoly price $p^m \in \arg\max_p p\,(1 - F(p))$ for the net value $u = v - w$ is unique:

1. in every perfect Bayesian equilibrium, whatever first-period price $p_1$ is posted, the buyer buys or takes the outside option in period 1, buying if $u > p_1$ and taking the outside option if $u < p_1$;
2. every perfect Bayesian equilibrium follows monopoly pricing on the equilibrium path, up to the choice of a null set of indifferent types, and all perfect Bayesian equilibria give the same payoffs: the seller earns $\delta\, p^m(1 - F(p^m))$, the period-1 sale at $p^m$ discounted once;
3. if $V$ and $W$ are closed, a perfect Bayesian equilibrium exists (this page's variant: the page assumes $V$ and $W$ closed and asserts existence of a perfect Bayesian equilibrium rather than one in monopoly strategies).

In particular the Coase conjecture fails: on the equilibrium path the game ends in period 1 at the price $p^m$. Essential uniqueness does not pin down prices off the equilibrium path.

## Proof sketch

*No delay.* Suppose some first-period price led a positive mass of types to wait, and let $\underline u$ be the lowest net value in the support of the waiting types. Choose $0 < \epsilon \le \frac{1-\delta}{\delta}\underline w$. Leaving later is worse than leaving now, so a positive mass of waiting types with net value below $\underline u + \epsilon$ buys in some period $t \ge 2$; by the lemma and the consistency of beliefs every price they then face is at least $\underline u$, so buying gives them at most $\delta^{t-1}(v - \underline u) < \delta^{t-1}(w + \epsilon) \le w$, and they would rather leave at once, a contradiction. So after any first price the buyer buys if $v - p_1 > w$ and leaves if $v - p_1 < w$; if a positive mass of types is indifferent, the seller's optimality requires them to buy. Hence the seller's first-period problem is $\max_{p_1} p_1(1 - F(p_1))$, whose unique solution is $p^m$, which gives items 1 and 2.

*Existence.* The support $S$ of the distribution of $(v,w)$ is compact and, as $V \times W$ is closed, contained in $V \times W$, so some type $(v_b, w_b) \in S$ has the largest net value $u_b$ on $S$; put $\hat p = \max\{u_b, 0\}$. Consider the profile in which the seller charges $p^m$ in period 1 and $\hat p$ in every later period; types in $S$ buy if $u$ is at least the current price and otherwise take the outside option, at every history; each type outside $S$, a null set, plays a best reply to the seller's strategy; and the seller's belief is the prior in period 1 and, at every history after the buyer has waited, the point mass on $(v_b, w_b)$. Waiting has probability zero under this profile, so Bayes' rule constrains no belief after a wait, and the seller's own prices leave its belief unchanged. A type in $S$ facing any price $p$ gets at most $\delta \max\{v - \hat p, w\} \le \delta w < w$ from waiting, since $v - \hat p \le v - u = w$; so taking the outside option beats waiting, and buying exactly when $u \ge p$ is optimal. With the point-mass belief the seller's best price is $\hat p$, which type $(v_b, w_b)$ accepts when $u_b \ge 0$; when $u_b < 0$ every price yields zero profit. In period 1 the buyer's behaviour gives the seller $p(1 - F(p))$ at price $p$, which is maximized at $p^m$.

## Depends on

- [Durable-good sale to a buyer with an outside option](durable-good-sale-to-a-buyer-with-an-outside-option.md)

## Proof depends on

- [Prices never fall to the lowest net value](prices-never-fall-to-the-lowest-net-value.md)

## Remarks

The source's claims beyond the statement above. Proposition 1 (p. 659) states: "There is a PBE in which the buyer and seller use monopoly strategies. This PBE is essentially unique." Its proof begins (p. 661): "To check that the monopoly strategies form a PBE is straightforward: if the buyer exits or buys in period $t = 1$, then charging the monopoly price forever is a best response; if the seller charges a constant price, then the buyer will exit or buy in period $t = 1$."

## Sources

- Simon Board and Marek Pycia, "Outside Options and the Failure of the Coase Conjecture", American Economic Review 104(2) (2014), 656–671, doi:10.1257/aer.104.2.656 (author-hosted copy of the published article: http://www.econ.ucla.edu/sboard/papers/coase.pdf), Section I, Lemma 1 and Proposition 1 with its proof (p. 659–661), for no delay and payoff equivalence; the existence statement and existence sketch under closed $V$ and $W$ are this page's own.
