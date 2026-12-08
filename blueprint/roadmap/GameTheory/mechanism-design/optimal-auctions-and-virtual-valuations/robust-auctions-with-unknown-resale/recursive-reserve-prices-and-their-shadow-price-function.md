# Recursive reserve prices and their shadow-price function

In the model of auctions with unknown resale, assume for every bidder (A1) the hazard rate $f_i/(1 - F_i)$ is nondecreasing, (A2) the reverse hazard rate $f_i/F_i$ is nonincreasing, and (A3) the [virtual valuations](../virtual-value.md) $\nu_i(\theta) = \theta - (1 - F_i(\theta))/f_i(\theta)$ satisfy $\nu_1(\theta) \le \cdots \le \nu_n(\theta)$ for every $\theta \in [0,1]$; let $r_i$ be the zero of $\nu_i$. Let $R_k(p)$ be the expected revenue of the Vickrey auction among bidders $1, \dots, k$ with common reserve price $p$ under truthful bidding, $R_0 \equiv 0$. Set $p_0 = 1$ and $\bar R_0 = 0$, and require for $k = 1, \dots, n$

$$\bar R_k = R_k(p_k) + F_k(p_k)\big[\bar R_{k-1} - R_{k-1}(p_k)\big] = \max_{p \in [0, p_{k-1}]} \Big\{ R_k(p) + F_k(p)\big[\bar R_{k-1} - R_{k-1}(p)\big] \Big\}. \tag{$*$}$$

Then there are unique sequences $p_1 \ge \cdots \ge p_n$ and $\bar R_1, \dots, \bar R_n$ satisfying $(*)$. Define $H : [p_n, 1) \to \mathbb{R}$ by

$$H(p) = \frac{\bar R_{k-1} - R_{k-1}(p)}{\prod_{j<k} F_j(p)} \quad \text{for } p \in [p_k, p_{k-1}), \ k = 1, \dots, n,$$

so that $H = 0$ on $[p_1, 1)$. Then:

1. $p_k > 0$ and $\nu_k(p_k) = H(p_k)$ for every $k$;
2. $H$ is differentiable on $[p_n, 1)$ (from the right at $p_n$) and, for $k \ge 2$ and $p \in [p_k, p_{k-1}]$,

$$\frac{d}{dp}\Big(H(p) \prod_{j<k} F_j(p)\Big) = \prod_{j<k} F_j(p) \sum_{j<k} \frac{f_j(p)\,\nu_j(p)}{F_j(p)}, \quad \text{equivalently} \quad H'(p) = \sum_{j<k} \frac{f_j(p)}{F_j(p)}\big[\nu_j(p) - H(p)\big];$$

3. $H$ is nonincreasing;
4. $p_k \ge r_k$ for every $k$, with $p_1 = r_1$.

Moreover the prices $p_1, \dots, p_n$ and the function $H$ are the unique ones satisfying items 1–3.

## Proof sketch

*Revenue of the Vickrey auction.* The payments of the Vickrey auction among bidders $1, \dots, k$ with common reserve $p$ depend only on the reports of those bidders, so under truthful bidding $R_k(p)$ depends only on $F_1, \dots, F_k$, and it may be computed in the model with the $k$ bidders $1, \dots, k$ alone. For $k = 1$, $R_1(p) = p(1 - F_1(p)) = \int_p^1 \nu_1(t) f_1(t)\, dt$, since $\frac{d}{dt}\big[t(1 - F_1(t))\big] = -\nu_1(t) f_1(t)$. For $k \ge 2$, in the $k$-bidder model this auction is the Ausubel–Cramton–Vickrey auction with all reserves equal to $p$, so truthful bidding is an equilibrium under Bertrand resale; it sells to the highest bidder $i^*$ when $\theta_{i^*} \ge p$, and the lowest types get $0$. At a profile without ties where it sells, $\theta_{(2)}$ is the second-highest of the $k$ values, so $v_{i^*} = \max\{\theta_{i^*}, \theta_{(2)}\} = \theta_{i^*}$ with $v'_{i^*} = 1$, and for $i \neq i^*$, $v_i = \max\{0, \theta_i - \theta_{(2)}\}\, \chi_{i^*} = 0$ with $v'_i = 0$; so the virtual surplus is $\nu_{i^*}(\theta_{i^*})$, and the revenue formula gives

$$R_k(p) = \sum_{i \le k} \int_p^1 \nu_i(t)\, f_i(t) \prod_{j \le k,\, j \neq i} F_j(t)\, dt.$$

The integrands are continuous, so $R_k$ is continuously differentiable with $R_k'(p)$ $= -\sum_{i \le k} \nu_i(p) f_i(p) \prod_{j \le k, j \neq i} F_j(p)$, and $R_k' = F_k R_{k-1}' - \nu_k f_k \prod_{j<k} F_j$.

*Existence.* The maximand in $(*)$ is continuous on the compact interval $[0, p_{k-1}]$, so it attains its maximum; choose $p_k$ among the maximizers and define $\bar R_k$ by $(*)$, recursively in $k$.

*Item 1.* $H$ is continuous at each $p_k$: by $(*)$ for $k-1$, $\bar R_{k-1} - R_{k-1}(p_{k-1})$ $= F_{k-1}(p_{k-1})[\bar R_{k-2} - R_{k-2}(p_{k-1})]$, so the formulas for consecutive intervals agree at $p_{k-1}$. Show item 1 together with $\bar R_k > R_k(0)$ by induction on $k$. For $k = 1$ the maximand is $R_1(p) = p(1 - F_1(p))$, positive on $(0,1)$ and $0$ at $p = 0$ and $p = 1$; so $p_1 \in (0,1)$, $\bar R_1 > 0 = R_1(0)$, and at the interior maximizer the derivative $R_1'(p_1) = -\nu_1(p_1) f_1(p_1)$ vanishes, giving $\nu_1(p_1) = 0 = H(p_1)$. For $k \ge 2$ the derivative of the maximand is

$$D_k(p) = R_k'(p) + f_k(p)\big[\bar R_{k-1} - R_{k-1}(p)\big] - F_k(p) R_{k-1}'(p) = f_k(p)\Big(\bar R_{k-1} - R_{k-1}(p) - \nu_k(p) \prod_{j<k} F_j(p)\Big).$$

Since $F_k(0) = 0$, the maximand equals $R_k(0)$ at $p = 0$, and $D_k(0) = f_k(0)[\bar R_{k-1} - R_{k-1}(0)] > 0$ by the induction hypothesis, so $p_k > 0$ and $\bar R_k > R_k(0)$. Also $D_k(p_k) = f_k(p_k)\,[H(p_k) - \nu_k(p_k)] \prod_{j<k} F_j(p_k)$, with all factors other than the bracket positive. If $p_k < p_{k-1}$, the maximizer is interior and $D_k(p_k) = 0$: for a maximizer the difference quotients are $\le 0$ from the right and $\ge 0$ from the left. If $p_k = p_{k-1}$, the left difference quotients at the right endpoint give $D_k(p_k) \ge 0$, so $H(p_k) \ge \nu_k(p_k)$, while $H(p_k) = H(p_{k-1}) = \nu_{k-1}(p_{k-1}) \le \nu_k(p_{k-1})$ by the induction hypothesis and (A3). In both cases $H(p_k) = \nu_k(p_k)$.

*Item 2.* On $[p_k, p_{k-1}]$, by continuity at the endpoints, $H(p)\prod_{j<k} F_j(p) = \bar R_{k-1} - R_{k-1}(p)$, whose derivative is $-R_{k-1}'(p)$, the stated right side. The product rule turns this into the formula for $H'$, with one-sided derivatives at the endpoints. At $p_k$ the formula for $[p_{k+1}, p_k]$ differs from the one for $[p_k, p_{k-1}]$ only by the term $j = k$, which vanishes at $p_k$ by item 1, so the one-sided derivatives agree and $H$ is differentiable there; on $[p_1, 1)$, $H = 0$, and the formula for $[p_2, p_1]$ gives left derivative $\frac{f_1(p_1)}{F_1(p_1)}\big(\nu_1(p_1) - H(p_1)\big) = 0$ at $p_1$.

*Item 3.* Fix $k \ge 2$. By the formula for $H'$ and (A3), $\nu_j \le \nu_{k-1}$ for $j < k$, so $H'(p) \le 0$ at every $p \in [p_k, p_{k-1}]$ with $H(p) \ge \nu_{k-1}(p)$, strictly if $H(p) > \nu_{k-1}(p)$. By item 1, $H(p_{k-1}) = \nu_{k-1}(p_{k-1})$, so $H'(p_{k-1}) \le 0$; and (A1) makes $(1 - F_{k-1})/f_{k-1}$ nonincreasing, so $\nu_{k-1}(p_{k-1}) - \nu_{k-1}(p) \ge p_{k-1} - p$ for $p < p_{k-1}$. Hence $H(p) - \nu_{k-1}(p) \ge (p_{k-1} - p) + o(p_{k-1} - p) > 0$ on some $[\hat p, p_{k-1})$, where then $H' < 0$, and the mean value theorem gives $H(\hat p) > H(p_{k-1})$. If $H(p) \le \nu_{k-1}(p_{k-1})$ for some $p \in [p_k, \hat p]$, let $p^\circ$ be the largest such $p$ (it exists by continuity, and $p^\circ < \hat p$); on $(p^\circ, \hat p)$, $H > \nu_{k-1}(p_{k-1}) \ge \nu_{k-1}$ since $\nu_{k-1}$ is increasing, so $H' \le 0$ there, and the mean value theorem gives $H(\hat p) \le H(p^\circ) \le \nu_{k-1}(p_{k-1}) = H(p_{k-1})$, a contradiction. So $H \ge \nu_{k-1}(p_{k-1}) \ge \nu_{k-1}$ on $[p_k, p_{k-1}]$, hence $H' \le 0$ there, and $H$ is nonincreasing on each such interval by the mean value theorem, hence on $[p_n, p_1]$ and, being $0$ on $[p_1, 1)$, on $[p_n, 1)$.

*Uniqueness and item 4.* Suppose prices and a function satisfy items 1–3. For $k = 1$, $H(p_1) = 0$ and item 1 give $\nu_1(p_1) = 0$, so $p_1 = r_1$, $\nu_1$ being strictly increasing by (A1). Given $p_1, \dots, p_{k-1}$, the linear equation of item 2 with the value $H(p_{k-1})$ determines $H$ on $[p_k, p_{k-1}]$ whatever $p_k$ is: two solutions differ by a function whose product with $\prod_{j<k} F_j$ has derivative $0$, hence is constant by the mean value theorem, and vanishes at $p_{k-1}$. By item 1, $p_k$ solves $\nu_k(p) = H(p)$. A solution satisfies $p_k \ge r_k$: otherwise, as $r_k \le r_1$ by (A3), $\nu_k(p_k) < \nu_k(r_k) = 0 = H(r_1) \le H(p_k) = \nu_k(p_k)$ by item 3. And there is at most one solution in $[0, p_{k-1}]$, since $\nu_k$ is strictly increasing and $H$ is nonincreasing. Since items 1–3 hold for every choice of maximizers in $(*)$, the prices, and then the $\bar R_k$ by $(*)$, are unique.

## Depends on

- [Auctions with unknown resale and the robust revenue problem](auctions-with-unknown-resale-and-the-robust-revenue-problem.md)
- [Virtual valuation](../virtual-value.md)

## Proof depends on

- [Expected revenue under Bertrand resale is expected virtual surplus](expected-revenue-under-bertrand-resale-is-expected-virtual-surplus.md)
- [Truthful bidding in an Ausubel–Cramton–Vickrey auction survives any resale](truthful-bidding-in-an-ausubel-cramton-vickrey-auction-survives-any-resale.md)
- [Derivative of an interval integral at the upper endpoint](../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Mean value theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- Gabriel Carroll and Ilya Segal, "Robustly Optimal Auctions with Unknown Resale Opportunities", Review of Economic Studies 86(4) (2019), 1527–1555, doi:10.1093/restud/rdy041 (advance article 2018), Section 4.4 (formulas (13)–(14)), Section 4.6 (formulas (19)–(21)) and Appendix D (Lemma 2 and the proofs of Claims 1–4, formulas (27)–(29)).
