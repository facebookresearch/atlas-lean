# Random sampling profit extraction is exactly 4-competitive

Fix a finite profile $b$ of nonnegative real bids. Independently assign each **bidder** to $L$ or $H$ by a fair coin, independently of all reports. Compute $A=\mathcal F(b_L)$ and $B=\mathcal F(b_H)$, using the unrestricted single-price profit, including zero on an empty part. Run the profit extractor with **target $B$ on $L$** and **target $A$ on $H$**. Both runs are executed. This is random sampling **profit extraction** (RSPE), not random sampling optimal pricing (RSOP), which offers the other sample’s optimizing *price*.

For each fixed partition the resulting mechanism is DSIC and individually rational: the target faced by any bidder depends only on the opposite part’s bids. Hence RSPE is universally truthful and truthful in expectation. For every $b$,

$$4\,\mathbb E_{L,H}[\operatorname{profit}(b;L,H)]\ \ge\ \mathcal F^{(2)}(b).$$

No smaller constant works for this mechanism. This is a bound on **expected profit for each profile**, not on realized profit for each partition.

## Proof sketch

The two contributions are $B\mathbf1_{B\le A}$ and $A\mathbf1_{A\le B}$. Their sum is at least $\min(A,B)$. For unequal targets it is exactly the smaller target; at $A=B>0$ both extractors succeed, so profit is $2A$, not $A$ (Definition 13.41 runs both). A lower bound, not equality, is what the proof of Theorem 13.42 needs.

When $\mathcal F^{(2)}(b)>0$, choose a maximizing rank $k\ge2$ and put $p=b_{(k)}$. Mark the top $k$ bidders, breaking ties only to identify a set. If $h$ of them land in $L$, posting $p$ gives $A\ge hp$ and $B\ge(k-h)p$. To see $\mathbb E[\min(h,k-h)]\ge k/4$, group the marked bidders into pairs, using one triple when $k$ is odd. Each pair contributes one to its smaller side with probability $1/2$; a triple contributes one with probability $3/4$. The smaller count of the union is at least the sum of the groups’ smaller counts. Multiply by $p$ to obtain the bound; a zero benchmark needs only nonnegative revenue.

For sharpness take bids $(1,2)$. With probability $1/2$ the bidders are separated, and total profit is $1$; otherwise it is zero. Thus expected profit is $1/2$ and the two-buyer benchmark is $2$. The ratio $4$ is attained, without a limiting argument. This comparison does not establish a fourfold guarantee for RSOP.

## Depends on

- [Digital goods auction and single-price benchmarks](digital-goods-auction-and-single-price-benchmarks.md)
- [Profit extraction for digital goods](profit-extraction-for-digital-goods.md)
- [Universally truthful and truthful-in-expectation randomized mechanisms](../dsic-characterizations/universally-truthful-and-truthful-in-expectation-randomized-mechanisms.md)

## Proof depends on

- [Universal truthfulness implies truthfulness in expectation, but not conversely](../dsic-characterizations/universal-truthfulness-implies-truthfulness-in-expectation-but-not-conversely.md)

## Sources

- J. D. Hartline and A. R. Karlin, “Profit Maximization in Mechanism Design”, in *Algorithmic Game Theory*, Cambridge University Press, 2007, §§13.4.4–13.4.5, Definitions 13.40–13.41 and Theorem 13.42, pp. 347–348. The tie calculation follows by applying the two inclusive extraction tests in the definition; the sharp two-bid comparison is described on pp. 345–346.
