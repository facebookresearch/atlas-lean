# Logarithmic market scoring rule (LMSR) cost-function market maker

- [Lmsr Loss](lmsr-loss.md)
- [Lmsr Price pos](lmsr-price-pos.md)
- [Sum lmsr Price](sum-lmsr-price.md)
- [Lmsr Cost zero](lmsr-cost-zero.md)
- [Lmsr Cost le](lmsr-cost-le.md)
- [Tendsto lmsr Loss single](tendsto-lmsr-loss-single.md)
- [LMSR cost function](lmsr-cost.md)
- [LMSR price](lmsr-price.md)
- [Worst-case loss of the LMSR market maker](lmsr-loss-le.md)
- [The LMSR instantaneous price is the derivative of the cost](deriv-update-lmsr-cost.md)
- [LMSR trade profit equals a log-score difference](trade-profit-eq-log-score.md)

## Weeks 12 and 13 of the course

These two weeks of the [semester on scoring rules, peer prediction and prediction markets](../../proper-scoring-rules-quadratic-logarithmic-and-l/README.md#a-semester-on-scoring-rules-peer-prediction-and-prediction-markets) build Hanson's market maker from the logarithmic market scoring rule of [Week 11](../README.md#week-11-market-scoring-rules) and measure what it can lose. Throughout, $b > 0$ is the liquidity, the outcome set has $n \ge 1$ elements, $q$ is the vector of shares the maker has sold (a share of outcome $i$ pays $1$ if $i$ occurs), and the maker starts at zero shares. Here $q$ denotes shares, not a report.

## Week 12: LMSR construction and prices

Objectives. Define the [cost](lmsr-cost.md) $C(q) = b \log\sum_j e^{q_j/b}$ and the [prices](lmsr-price.md) $p_i(q) = e^{q_i/b}/\sum_j e^{q_j/b}$. Recover the cost from the requirement that trading pays the scaled log score, with the prices and the constant fixed at zero shares. Compute prices and a finite trade in a three-outcome market. Prove that costs along a path of trades depend only on its endpoints, and distinguish a price from the average cost of a finite trade.

Prerequisites. Weeks 5 and 11; [positive prices](lmsr-price-pos.md), [prices summing to one](sum-lmsr-price.md), [the cost at zero shares](lmsr-cost-zero.md), [the price as the derivative of the cost](deriv-update-lmsr-cost.md) and [trade profit as a log-score difference](trade-profit-eq-log-score.md). Reading: H, section Market Scoring Rules, the exponential market maker; Y. Chen and D. M. Pennock, [A Utility Framework for Bounded-Loss Market Makers](https://arxiv.org/abs/1206.5252), UAI 2007, for the cost-function form.

A trader who moves the shares from $q$ to $q'$ pays $C(q') - C(q)$ and receives $q'_i - q_i$ if outcome $i$ occurs. Her profit is

$$\big(q'_i - q_i\big) - \big(C(q') - C(q)\big) = b\,\big(\log p_i(q') - \log p_i(q)\big),$$

which is the Week 11 payment of the logarithmic rule scaled by $b$, with the forecast posted by the maker playing the role of the report. Every logarithm here is of a positive number, because each $p_i(q)$ is a ratio of exponentials. So every price is positive at finite shares, the prices sum to one, and the posted forecasts are interior, as Week 11 requires.

Recovering the cost. Suppose a cost $C$ and positive prices $p(q)$ summing to one satisfy the log-score claim from zero shares: for every outcome and every share vector, $q_i - (C(q) - C(0)) = b\,(\log p_i(q) - \log p_i(0))$, so that holding $q$, net of what it cost from zero shares, pays the change in the scaled log score. Exponentiating gives $p_i(q) = p_i(0)\, e^{(q_i - (C(q) - C(0)))/b}$, and summing over $i$ with $\sum_i p_i(q) = 1$ gives

$$C(q) - C(0) = b \log \sum_i p_i(0)\, e^{q_i/b}.$$

The claim alone leaves the prices at zero shares and the constant $C(0)$ free. Imposing uniform prices at zero shares, $p_i(0) = 1/n$, gives $C(q) - C(0) = b\log\sum_j e^{q_j/b} - b\log n$, and imposing $C(0) = b\log n$ then gives the cost above, with $p_i(q) = e^{q_i/b}/\sum_j e^{q_j/b}$. Every logarithm in the derivation is of a positive number, because the prices are positive.

Paths and quotes. For any finite path of share vectors $q^0, q^1, \dots, q^T$, the payments $C(q^t) - C(q^{t-1})$ telescope to $C(q^T) - C(q^0)$, as in Week 11, so splitting a trade costs nothing extra. The price $p_i(q)$ is the derivative of the cost along outcome $i$ at the current shares, the cost of an infinitesimal purchase. A finite purchase of $\Delta$ shares of outcome $i$ costs

$$C(q + \Delta e_i) - C(q) = b \log\big(1 - p_i(q) + p_i(q)\, e^{\Delta/b}\big),$$

because the sum of exponentials changes from $\Sigma$ to $\Sigma\,(1 - p_i + p_i e^{\Delta/b})$. When $n > 1$, so that $0 < p_i(q) < 1$, and $\Delta \ne 0$, that quote is not $\Delta\,p_i(q)$. At $\Delta = 0$ both are $0$, and with a single outcome the price is $1$ and the quote is exactly $\Delta$.

Lean declarations. In `MathlibExt.GameTheory.LMSR`: [`logScoreClaim_iff`](https://github.com/facebookresearch/atlas-lean/blob/72fd21f0f9414b4ea104424008ff2002024f69c9/MathlibExt/GameTheory/LMSRMarket.lean#L181) (the cost and prices are the only ones satisfying the log-score claim from zero shares, normalized by $C(0) = b\log n$ and uniform prices at zero shares), [`cost_sub_eq_of_logScoreClaim`](https://github.com/facebookresearch/atlas-lean/blob/72fd21f0f9414b4ea104424008ff2002024f69c9/MathlibExt/GameTheory/LMSRMarket.lean#L153), [`sum_range_tradeProfit`](https://github.com/facebookresearch/atlas-lean/blob/72fd21f0f9414b4ea104424008ff2002024f69c9/MathlibExt/GameTheory/LMSRMarket.lean#L222) (path telescoping) and [`expectedTradeProfit_lt`](https://github.com/facebookresearch/atlas-lean/blob/72fd21f0f9414b4ea104424008ff2002024f69c9/MathlibExt/GameTheory/LMSRMarket.lean#L242).

### Week 12 exercises

Exercise 12.1 (compute). Take $b = 1$, three outcomes and $q = (\log 3, \log 2, 0)$. Compute the prices and the cost. Then buy $\log 3$ shares of outcome $1$: compute the payment, the average price per share, the new prices, and the trader's profit under each outcome, and check the log-score identity.

Exercise 12.2 (derive). Derive the finite-purchase formula, and prove that for $n > 1$, hence $0 < p_i < 1$, the quote exceeds $\Delta\,p_i$ for every $\Delta \ne 0$. What happens for $n = 1$?

Exercise 12.3 (test a stronger claim). Claim A: the price is the cost per share of any trade. Claim B: selling enough shares of an outcome drives its price to zero. Test both.

### Week 12 solutions

Solution 12.1. $\sum_j e^{q_j} = 3 + 2 + 1 = 6$, so the prices are $(1/2, 1/3, 1/6)$ and $C(q) = \log 6$. After the purchase the shares are $(2\log 3, \log 2, 0)$ with $\sum_j e^{q_j} = 9 + 2 + 1 = 12$, so the trader pays $\log 12 - \log 6 = \log 2 \approx 0.693$, an average of $\log 2/\log 3 \approx 0.631$ per share, between the old price $1/2$ and the new price $9/12 = 3/4$. The new prices are $(3/4, 1/6, 1/12)$. If outcome $1$ occurs the profit is $\log 3 - \log 2 = \log\tfrac32 = \log\tfrac34 - \log\tfrac12$. If outcome $2$ occurs it is $-\log 2 = \log\tfrac16 - \log\tfrac13$, and if outcome $3$ occurs it is $-\log 2 = \log\tfrac1{12} - \log\tfrac16$.

Solution 12.2. Let $\Sigma = \sum_j e^{q_j/b}$. Only the $i$-th exponential changes, so the new sum is $\Sigma - e^{q_i/b} + e^{(q_i + \Delta)/b} = \Sigma\,(1 - p_i + p_i e^{\Delta/b})$, and taking $b\log$ of the ratio gives the formula. The logarithm is concave and strictly so, hence $\log\big((1-p_i)\cdot 1 + p_i e^{\Delta/b}\big) > (1-p_i)\log 1 + p_i \cdot \Delta/b$ when $0 < p_i < 1$ and $e^{\Delta/b} \ne 1$. Multiplying by $b$ gives quote $> \Delta\,p_i$: a buyer pays more than the current price per share, and a seller ($\Delta < 0$) receives less. With $n = 1$ the price is $1$, the formula gives $b\log e^{\Delta/b} = \Delta$, and price and quote agree.

Solution 12.3. Claim A is false by Exercise 12.1: the price of outcome $1$ was $1/2$, the purchase cost $0.631$ per share. Claim B is false at every finite share vector: $p_i(q) > 0$ always, and selling $s$ shares of outcome $i$ gives $p_i = e^{(q_i - s)/b}/(e^{(q_i - s)/b} + \sum_{j\ne i} e^{q_j/b})$, which, when $n > 1$, tends to $0$ as $s \to \infty$ without reaching it. With a single outcome there is nothing to sell against: the price is $1$ at every share vector.

## Week 13: Gauge shifts and the market maker's risk

Objectives. Show that adding the same number of shares of every outcome raises the cost by exactly that number and leaves the prices unchanged. Prove the worst-case loss bound $b\log n$, show that it is a supremum which is not attained when $n > 1$, and work the cases $n = 1$ and $n = 2$.

Prerequisites. Week 12; [the cost bound](lmsr-cost-le.md), [the maker's loss](lmsr-loss.md), [its bound](lmsr-loss-le.md) and [its limit](tendsto-lmsr-loss-single.md). Translation equivariance of log-sum-exp, $\log\sum_j e^{z_j + c} = c + \log\sum_j e^{z_j}$, and translation invariance of the softmax are the declarations [`Real.logSumExp_add_const`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/Analysis/SpecialFunctions/LogSumExp.lean#L178) and [`Real.softmax_add_const`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/Analysis/SpecialFunctions/LogSumExp.lean#L185) of `MathlibExt.Analysis.SpecialFunctions.LogSumExp`. Reading: H, sections Market Scoring Rules (the condition $m(x + \alpha\mathbf 1) = m(x)$) and Costs of Market Scoring Rules.

Gauge shift. For every real $s$, positive or negative,

$$C(q + s\mathbf 1) = b\log\Big(e^{s/b}\sum_j e^{q_j/b}\Big) = C(q) + s, \qquad p_i(q + s\mathbf 1) = p_i(q).$$

A basket of one share of every outcome pays exactly $1$ whatever happens, and the maker sells it for exactly $1$; shifting all shares by $s$ buys $s$ such baskets when $s > 0$ and sells $-s$ of them when $s < 0$. Either way the trade pays $s$ in every outcome and costs exactly $s$, so its net profit is zero whatever happens, and the prices are unchanged.

Risk. The maker's loss when outcome $i$ occurs, after trades that took the shares from $0$ to $q$, is what it pays out minus what it collected, $L_i(q) = q_i - (C(q) - C(0))$. Because $e^{q_i/b} \le \sum_j e^{q_j/b}$, $q_i \le C(q)$, hence $L_i(q) \le C(0) = b\log n$. For $n > 1$ the other exponentials are positive, so $q_i < C(q)$ and the loss is strictly below $b \log n$ at every finite $q$. Buying $t$ shares of outcome $i$ only, $L_i = t - b\log(e^{t/b} + n - 1) + b\log n \to b\log n$ as $t \to \infty$. So for $n > 1$, $b \log n$ is the supremum of the loss and is never attained; for $n = 1$ the bound $b\log 1 = 0$ is attained at every share vector (Solution 13.2). H gives the same bound as the entropy of the uniform initial forecast, the most the sponsor can pay when traders become certain. None of this is a statement about revenue in auctions.

Lean declarations. In `MathlibExt.GameTheory.LMSR`: [`lmsrCost_add_const`](https://github.com/facebookresearch/atlas-lean/blob/72fd21f0f9414b4ea104424008ff2002024f69c9/MathlibExt/GameTheory/LMSRMarket.lean#L79), [`lmsrPrice_add_const`](https://github.com/facebookresearch/atlas-lean/blob/72fd21f0f9414b4ea104424008ff2002024f69c9/MathlibExt/GameTheory/LMSRMarket.lean#L89) and [`lmsrLoss_add_const`](https://github.com/facebookresearch/atlas-lean/blob/72fd21f0f9414b4ea104424008ff2002024f69c9/MathlibExt/GameTheory/LMSRMarket.lean#L98) (the gauge shift), [`lmsrLoss_lt`](https://github.com/facebookresearch/atlas-lean/blob/72fd21f0f9414b4ea104424008ff2002024f69c9/MathlibExt/GameTheory/LMSRMarket.lean#L270) (the bound is not attained when $n > 1$) and [`isLUB_range_lmsrLoss`](https://github.com/facebookresearch/atlas-lean/blob/72fd21f0f9414b4ea104424008ff2002024f69c9/MathlibExt/GameTheory/LMSRMarket.lean#L288) (it is the supremum).

### Week 13 exercises

Exercise 13.1 (compute). With $b = 1$ and two outcomes at shares $(0, \log 3)$, compute the prices and the cost, then repeat after shifting all shares by $s = -2$ and by $s = 1/2$.

Exercise 13.2 (derive). Prove the gauge identity for two outcomes and arbitrary $b > 0$ and real $s$, and the loss bound, its strictness for $n > 1$ and its limit. Show that for $n = 1$ the loss is $0$ at every share level.

Exercise 13.3 (test a stronger claim). Claim A: with two outcomes the maker can lose $b\log 2$. Claim B: two trades of the same cost expose the maker equally. Test B with $b = 1$, the basket $(1,1)$, and a purchase of outcome $1$ alone costing the same.

### Week 13 solutions

Solution 13.1. $e^0 + e^{\log 3} = 4$: prices $(1/4, 3/4)$, cost $\log 4 \approx 1.386$. Shifting by $s$ multiplies both exponentials by $e^{s}$, so the prices stay $(1/4, 3/4)$ and the cost becomes $\log 4 + s$: $\log 4 - 2 \approx -0.614$ for $s = -2$ and $\log 4 + \tfrac12$ for $s = \tfrac12$.

Solution 13.2. $C(q + s\mathbf 1) = b\log(e^{(q_1+s)/b} + e^{(q_2+s)/b}) = b\log e^{s/b} + b\log(e^{q_1/b} + e^{q_2/b}) = s + C(q)$, and in each price the factor $e^{s/b}$ cancels. The bound and its strictness are shown above. For the limit, the sum of exponentials at $t e_i$ is $e^{t/b} + (n-1)$, so $L_i = t - b\log(e^{t/b} + n - 1) + b\log n = b\log n - b\log(1 + (n-1)e^{-t/b}) \to b\log n$. For $n = 1$, $C(q) = b\log e^{q/b} = q$ and $C(0) = b\log 1 = 0$, so $L(q) = q - q = 0$: with one outcome nothing is uncertain, and the bound $b\log 1 = 0$ is attained.

Solution 13.3. Claim A is false: by Exercise 13.2 the loss is strictly below $b\log 2$ at every finite $q$, and at zero trade it is $0$, although the bound is $b \log 2$. Claim B is false: the basket $(1,1)$ costs $C(1,1) - C(0,0) = 1$ and pays $1$ in either outcome, so the maker's loss is $0$ in both. Buying $t$ shares of outcome $1$ alone costs $\log\big((e^t + 1)/2\big)$, which equals $1$ at $t = \log(2e - 1) \approx 1.490$; the maker then loses about $0.490$ if outcome $1$ occurs and gains $1$ if outcome $2$ occurs. The price vector after the basket is still $(1/2,1/2)$; after the single purchase it is about $(0.816, 0.184)$.
