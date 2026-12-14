# Revelation principle

A mechanism gives each agent a set of actions and maps action profiles to outcomes; each agent has a private type and a utility over outcomes, with monetary transfers counted as part of the outcome. The revelation principle says that every equilibrium of every mechanism is reproduced, outcome for outcome, by the truthful equilibrium of a direct mechanism in which agents report their types: the direct mechanism plays the equilibrium strategies on the agents' behalf, so an agent who gained by lying to it would have gained by deviating in the original mechanism (Myerson 1979, Theorem 2; Myerson 1981, Lemma 1; Nisan 2007, Proposition 9.25). The statements here cover dominant-strategy equilibria and Bayesian Nash equilibria in pure strategies over finite type spaces; Myerson's Theorem 2 also allows randomized response plans.

- [Dominant-strategy profile](is-dominant-strategy-profile.md)
- [Dominant-strategy incentive compatibility](is-dominant-strategy-incentive-compatibl.md)
- [Revelation principle (dominant strategies)](revelation-principle-dominant-strategy.md)
- [Dominant strategies give pure Nash equilibria](is-pure-nash-of-is-dominant-strategy-pro.md)
- [Interim expected utility](interim-utility.md)
- [Bayesian Nash equilibrium](is-bayes-nash.md)
- [Bayesian incentive compatibility](is-bayes-incentive-compatible.md)
- [Bayesian incentive compatibility as a truthful equilibrium](is-bayes-nash-id-iff.md)
- [Revelation principle (Bayesian, pure strategies)](revelation-principle-bayes-nash.md)
- [Dominant strategies are Bayesian Nash](is-bayes-nash-of-is-dominant-strategy-pr.md)
- [Strategy-proof mechanisms are Bayesian incentive compatible](is-bayes-incentive-compatible-of-is-domi.md)
- [Ex Ante Utility](ex-ante-utility.md)
- [Sum interim Utility eq ex Ante Utility](sum-interim-utility-eq-ex-ante-utility.md)
- [Is Bayes Nash](is-bayes-nash-2.md)
- [Is Ex Ante Incentive Compatible](is-ex-ante-incentive-compatible.md)
- [Is Ex Ante Incentive Compatible iff](is-ex-ante-incentive-compatible-iff.md)
- [Interim Utility nonneg of ex Post](interim-utility-nonneg-of-ex-post.md)
- [Ex Ante Utility nonneg of interim](ex-ante-utility-nonneg-of-interim.md)

## Constructing a finite revenue program

After direct revelation, the designer chooses one lottery and one vector of transfers for **each report profile**, not just for profiles that occur under the prior. The following construction turns a finite auction into a linear program without assuming independent buyers.

Let $I$ be a finite set of buyers, $T_i$ their finite nonempty type sets, $T=\prod_i T_i$, and $F$ a finite nonempty set of feasible allocations. A private value $v_i(t,a)$ is specified for every $t\in T_i$ and $a\in F$. Write $\mu(b)$ for the nonnegative mass of profile $b$, with $\sum_{b\in T}\mu(b)=1$. Buyers are risk neutral, utility is quasilinear, and the outside utility is zero.

### 1. Make the columns

For each $b\in T$ introduce $x_{b,a}\ge 0$ for $a\in F$, with $\sum_a x_{b,a}=1$, and a free real variable $p_{b,i}$ for each buyer. Positive payment goes to the seller; a negative payment is a subsidy. For indivisible items, use *whole feasible assignments* as $F$. Drawing one assignment from $x_b$ is not the same as drawing a separate allocation for each buyer.

### 2. Make the deviation rows

Put $u_i(t;b)=\sum_a x_{b,a}v_i(t,a)-p_{b,i}$. For [dominant-strategy truthfulness](is-dominant-strategy-incentive-compatibl.md), enumerate every buyer $i$, profile $b=(t,s)$ and alternative report $r\in T_i$, where $s$ lists all rival reports. Require $u_i(t;(r,s))-u_i(t;(t,s))\le 0$. Add $-u_i(t;(t,s))\le 0$ for ex-post individual rationality. These comparisons average the mechanism's own randomization at a fixed profile; they do not assert truthfulness for every draw.

### 3. For Bayesian truthfulness, weight each deviation by the true profile

For each $i,t,r$, multiply the deviation row at $(t,s)$ by $\mu(t,s)$ and sum over $s$ before imposing the inequality. Sum the participation rows in the same way for each $i,t$. These are [interim utilities](interim-utility.md): the weights come from the **true** type, even in the term with the false report. Dividing by the marginal mass of $t$ gives the conditional expectation when that mass is positive. When it is zero, the interim row is zero, but all report profiles still need a feasible lottery.

### 4. Read the solution in both directions

Maximize $\sum_b\mu(b)\sum_i p_{b,i}$. A feasible point implements its objective by sampling the specified whole allocation and charging the stated transfers. Conversely a truthful, individually rational mechanism of the chosen class supplies a feasible point by recording its lottery and expected transfers at each report. This identifies the attainable revenues, not just an upper bound or a candidate auction. See the [two equivalences and their precise hypotheses](https://github.com/facebookresearch/atlas-lean/blob/0bfbbc4055f42e32d7e9b39ace603192de01a8dc/docs/teaching/multi-parameter-revenue-optimal-auctions-proofs.md#week-7).

### Why the prior is indexed by the true type

Two buyers have binary types. The joint prior puts mass $1/2$ on each of $(0,0)$ and $(1,1)$. Allocate nothing, worth zero to every type of both buyers. Buyer 2 pays zero. Buyer 1 pays $-1,1,3,0$ at the respective report profiles $(0,0),(0,1),(1,0),(1,1)$. With rivals reporting truthfully, type $0$ receives a subsidy of $1$ rather than paying $3$ by lying; type $1$ pays zero rather than $1$. Thus the rule is Bayesian truthful and interim individually rational.

For type $1$ reporting $0$, the unnormalized deviation row is $0-(1/2)\cdot 1=-1/2$. If the false-report term were weighted by $\mu(0,s)$ rather than $\mu(1,s)$, it would use the subsidy at $(0,0)$ instead and the row would be $0-(1/2)\cdot(-1)=1/2$, incorrectly rejecting the rule. Replacing the prior by the product of its marginals is a different error: conditional on type $1$, truth then costs $3/2$ and lying costs zero on average. Nor is the original rule dominant-strategy truthful: with true type $1$ and rival report $0$, lying saves $4$.

### A check on an optimality certificate

One buyer values one item at $1$ or $3$, each with probability $1/2$. Write $x_t$ for the sale probability and $p_t$ for payment. Low-type participation gives $p_1\le x_1$ and high-type truthfulness gives $p_3\le p_1+3(x_3-x_1)$. Thus $(p_1+p_3)/2\le 3x_3/2-x_1/2\le 3/2$. Posting price $3$, with trade at equality, attains the bound. For larger programs the same check multiplies upper inequalities by nonnegative weights and normalization equalities by signed weights. Their combined left side must equal the revenue objective **on every column**, including the free payment columns. A feasible point matching the resulting bound certifies a maximum; mere feasibility does not. The [three-type certificate](https://github.com/facebookresearch/atlas-lean/blob/0bfbbc4055f42e32d7e9b39ace603192de01a8dc/docs/teaching/multi-parameter-revenue-optimal-auctions-proofs.md#week-8) gives an example with two items.

## Related topics

- [Myerson's lemma and revenue equivalence](../myerson-s-lemma-and-revenue-equivalence/README.md): incentive compatibility of direct mechanisms in single-parameter environments.
- [Correlated equilibria](../../noncooperative-games/correlated-equilibria/README.md): the same revelation argument reduces any correlation device to direct recommendations that the players obey.
- [Gibbard–Satterthwaite theorem](../../social-choice/gibbard-satterthwaite-theorem/README.md): strategy-proof direct mechanisms without money.
