# Maxmin foundation of dominant-strategy auctions

Chung and Ely gave a foundation for dominant-strategy mechanisms: an auctioneer who knows the distribution of private values but not the bidders' beliefs about one another, and who evaluates each mechanism by its worst case over those beliefs, finds a dominant-strategy auction optimal when values are regular.

**Setting.** A risk-neutral seller with value zero sells a single object to $n\ge 1$ risk-neutral bidders. Bidder $i$ has quasilinear utility $v_i x_i-p_i$, where $x_i$ indicates receipt of the object and $p_i$ is the payment, and a private value $v_i\in[\underline v_i,\overline v_i]$; the auctioneer's prior over values is the product of distributions $H_i$ with continuous densities $h_i>0$, and it is regular:

$$
\varphi_i(v_i)=v_i-\frac{1-H_i(v_i)}{h_i(v_i)}\ \text{ is increasing for each }i .
$$

A belief model is a type space whose types carry a value and beliefs over others' types, with the auctioneer's marginal over values equal to the prior. For a mechanism $\Gamma$, let $R(\Gamma,\mathcal{T})$ be the supremum of expected revenue over the Bayesian equilibria of $\Gamma$ on belief model $\mathcal{T}$ that satisfy interim individual rationality, have a measurable outcome, and give each bidder a payment that is integrable under the auctioneer's distribution of type profiles and has a finite interim expectation for every type. Put $R(\Gamma,\mathcal{T})=-\infty$ if there is none, and let the guaranteed revenue be $\inf_{\mathcal{T}}R(\Gamma,\mathcal{T})$.

**Theorem (Chung and Ely 2007).** Under regularity, the dominant-strategy optimal auction, which allocates to a bidder with the highest nonnegative virtual value $\varphi_i(v_i)$ and charges threshold prices, maximizes guaranteed revenue among all mechanisms; its guaranteed revenue equals its dominant-strategy revenue $\mathbb{E}\bigl[\max(0,\max_i\varphi_i(v_i))\bigr]$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- One of the belief models is the usual independent one: a bidder's type is her value, and she believes that the other values are drawn from the product of their distributions $H_j$. The guarantee of a mechanism is at most its revenue on this model. An equilibrium there of the kind admitted in $R$ induces a measurable direct mechanism that is Bayesian incentive compatible and interim individually rational. Since each bidder's payment is integrable, the expected total receipts equal the sum of the expected interim payments. If there is no such equilibrium, the revenue is $-\infty$.
- On that model, revenue is bounded by the revenue of the best ex post (equivalently, with private values, dominant-strategy) mechanism, which by Myerson's analysis equals the expected maximal nonnegative virtual value: by the envelope formula for interim utilities the direct mechanism earns at most the expected virtual value $\mathbb{E}\bigl[\sum_i\varphi_i(v_i)x_i(v)\bigr]$ of its allocation. The mechanism itself need not be ex post individually rational, since it may charge a bidder too much at some profiles and pay her at others.
- Regularity ensures that the virtual-value maximizing allocation is monotone, so the dominant-strategy optimal auction achieves this bound in every belief model. Its payments are bounded, so its truthful equilibrium is admitted in $R$.

## Sources

- [Chung and Ely, Foundations of Dominant-Strategy Mechanisms, Review of Economic Studies 74 (2007), 447-476](https://doi.org/10.1111/j.1467-937x.2007.00427.x)
