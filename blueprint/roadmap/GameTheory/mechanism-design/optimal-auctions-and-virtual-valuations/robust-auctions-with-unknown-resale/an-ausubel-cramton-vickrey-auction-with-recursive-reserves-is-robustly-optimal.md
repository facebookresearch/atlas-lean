# An Ausubel–Cramton–Vickrey auction with recursive reserves is robustly optimal

In the model of [auctions with unknown resale](auctions-with-unknown-resale-and-the-robust-revenue-problem.md), assume for every bidder (A1) the hazard rate $f_i/(1 - F_i)$ is nondecreasing, (A2) the reverse hazard rate $f_i/F_i$ is nonincreasing, and (A3) the [virtual valuations](../virtual-value.md) $\nu_i(\theta) = \theta - (1 - F_i(\theta))/f_i(\theta)$ satisfy $\nu_1(\theta) \le \cdots \le \nu_n(\theta)$ for every $\theta \in [0,1]$. Let $R_k(p)$ be the expected revenue of the Vickrey auction among bidders $1,\dots,k$ with common reserve price $p$ under truthful bidding, $R_0 \equiv 0$; set $p_0 = 1$, $\bar R_0 = 0$, and for $k = 1,\dots,n$

$$\bar R_k = R_k(p_k) + F_k(p_k)\big[\bar R_{k-1} - R_{k-1}(p_k)\big] = \max_{p \in [0, p_{k-1}]} \Big\{ R_k(p) + F_k(p)\big[\bar R_{k-1} - R_{k-1}(p)\big] \Big\}.$$

Then these conditions define unique reserve prices $p_1 \ge \cdots \ge p_n$; under the Bertrand resale procedure $v$ the ACV auction with these reserves maximizes $\mathrm{Rev}(\Gamma, v)$ over all auctions $\Gamma$, with revenue $\bar R_n$; and this ACV auction solves the robust revenue problem $\max_\Gamma \inf_v \mathrm{Rev}(\Gamma, v)$.

## Proof sketch

Uniqueness of the reserves, and the function $H$ with its properties 1–4, come from the lemma on recursive reserve prices. Write $\bar\chi$ for the ACV auction with these reserves and $v$ for Bertrand resale.

*Revenue $\bar R_n$.* By the theorem on ACV auctions, truthful participation is an equilibrium of $\bar\chi$ under every resale procedure. Compare the ACV auction on bidders $1,\dots,k$ with the Vickrey auction with reserve $p_k$ on the same bidders; both are compared through their payment rules under truthful reports, which depend only on the values of bidders $1, \dots, k$ (resale plays no role in revenue). If $\theta_k > p_k$, both sell to the highest bidder at $\max\{p_k, \text{second-highest value}\}$: a winner other than $k$ pays the second-highest value, which is at least $\theta_k > p_k$, and $k$ as winner pays the second-highest value when another bidder beats his reserve, which then exceeds $p_j \ge p_k$. If $\theta_k < p_k$, then $\theta_k$ is below every reserve and below every price either auction can charge, so bidder $k$ never wins or sets a price, and the two auctions reduce to the ACV auction with reserves $p_1, \dots, p_{k-1}$, with revenue $\bar R_{k-1}$, and the Vickrey auction with reserve $p_k$ on bidders $1, \dots, k-1$, with revenue $R_{k-1}(p_k)$. By independence the ACV revenue is $R_k(p_k) - F_k(p_k) R_{k-1}(p_k) + F_k(p_k) \bar R_{k-1} = \bar R_k$, and by induction $\bar\chi$ earns $\bar R_n$.

*Upper bound by Lagrangian duality.* Under the fixed procedure $v$, consider a direct auction $(\chi, \psi)$ satisfying incentive compatibility and participation of every type. The slack in bidder $i$'s constraint against reporting $\hat\theta_i$,

$$S_i(\theta_i, \hat\theta_i; \chi) = \int_{\hat\theta_i}^{\theta_i} \mathbb{E}_{\tilde\theta_{-i}}\big[v'_i(\chi(\tau, \tilde\theta_{-i}); \tau, \tilde\theta_{-i})\big] d\tau - \mathbb{E}_{\tilde\theta_{-i}}\big[v_i(\chi(\hat\theta_i, \tilde\theta_{-i}); \theta_i, \tilde\theta_{-i}) - v_i(\chi(\hat\theta_i, \tilde\theta_{-i}); \hat\theta_i, \tilde\theta_{-i})\big],$$

is, by the envelope formula for $U_i$, the gain $U_i(\theta_i)$ minus the payoff from that deviation, hence $\ge 0$. For nonnegative measures $M_i$ on $[0,1]^2$ let $L(\chi, M) = \mathbb{E}[\text{virtual surplus of } \chi]$ $+ \sum_i \iint S_i\, dM_i$. By the revenue formula and $U_i(0) \ge 0$, the revenue of $\chi$ is at most its expected virtual surplus, hence at most $L(\chi, M)$. If (a) $\bar\chi$ maximizes $L(\cdot, M)$ over allocation rules and (b) $S_i(\cdot, \cdot; \bar\chi) = 0$ on the support of each $M_i$, then $L(\chi, M) \le L(\bar\chi, M)$, which is the expected virtual surplus of $\bar\chi$, which is its revenue $\bar R_n$, because in $\bar\chi$ the type $0$ never wins, pays nothing and gains nothing in resale, so $U_i(0) = 0$.

*Multipliers.* For $i < n$ let

$$\bar\Lambda_i(\theta) = \begin{cases} \frac{f_i(p_n)}{F_i(p_n)}\,[H(p_n) - \nu_i(p_n)] & \theta < p_n, \\ \frac{f_i(\theta)}{F_i(\theta)}\,[H(\theta) - \nu_i(\theta)] & \theta \in [p_n, p_i], \\ 0 & \theta > p_i. \end{cases}$$

On $[p_n, p_i]$, $H - \nu_i$ is nonincreasing (by (A1) and property 3) and $\ge H(p_i) - \nu_i(p_i) = 0$ (property 1), and $f_i/F_i$ is positive and nonincreasing (A2), so $\bar\Lambda_i$ is nonincreasing, nonnegative and continuous, vanishing at $p_i$. Hence $\Lambda_i = \bar\Lambda_i(p_n) - \bar\Lambda_i$ is nondecreasing and continuous, and defines a Lebesgue–Stieltjes measure supported on $[p_n, p_i]$; let $\hat\Lambda_i$ be the measure with density $f_i$ on $[0, p_i]$, let $M_i$ be the restriction of $\Lambda_i \times \hat\Lambda_i$ to $\{\hat\theta_i \le \theta_i\}$, and $M_n = 0$.

*(b) Complementary slackness.* Let $\theta_i \le p_i$ and $\hat\theta_i < \theta_i$. A downward report cannot make bidder $i$ beat his reserve, so it changes his payoff only if he wins under truthful reporting, in which case another bidder beats his reserve and $i$ pays the second-highest value $\theta_{(2)}$; if the report cedes the object, it goes to the next-highest bidder, from whom $i$ buys at $\theta_{(2)}$ under Bertrand resale. Payoffs are unchanged, so $S_i(\theta_i, \hat\theta_i; \bar\chi) = 0$ on $[p_n, p_i] \times [0, p_i] \cap \{\hat\theta_i \le \theta_i\}$.

*Modified virtual values.*

$$
\theta \mapsto \mathbb{E}[v_i(\chi(\hat\theta_i, \tilde\theta_{-i}); \theta, \tilde\theta_{-i})]
$$

is $1$-Lipschitz, hence absolutely continuous, with derivative

$$
\mathbb{E}[v'_i(\chi(\hat\theta_i, \tilde\theta_{-i}); \theta, \tilde\theta_{-i})]
$$

, so the fundamental theorem of calculus writes $S_i(\theta, \hat\theta_i; \chi)$ $= \int_{\hat\theta_i}^{\theta} s(\tau)\, d\tau$ with

$$
s(\tau) = \mathbb{E}[v'_i(\chi(\tau, \tilde\theta_{-i}); \tau, \tilde\theta_{-i}) - v'_i(\chi(\hat\theta_i, \tilde\theta_{-i}); \tau, \tilde\theta_{-i})]
$$

, bounded. Exchanging the order of integration (Fubini, for Lebesgue measure and the finite measure $\Lambda_i$) and using $\Lambda_i([\tau, 1]) = \bar\Lambda_i(\tau)$, as $\Lambda_i$ is continuous and $\bar\Lambda_i(1) = 0$,

$$\int_{(\hat\theta_i, 1]} S_i(\theta, \hat\theta_i; \chi)\, d\Lambda_i(\theta) = \int_{\hat\theta_i}^1 \bar\Lambda_i(\tau)\, s(\tau)\, d\tau,$$

the source's integration by parts. Integrating over $\hat\theta_i$ against $f_i$ (the integrand vanishes for $\hat\theta_i > p_i$) and exchanging the order once more, the first part of $s$ gives

$$
\mathbb{E}\big[\frac{F_i(\tilde\theta_i)}{f_i(\tilde\theta_i)} \bar\Lambda_i(\tilde\theta_i)\, v'_i(\chi(\tilde\theta); \tilde\theta)\big]
$$

and the second gives

$$
-\mathbb{E}\big[\int_{\tilde\theta_i}^1 \bar\Lambda_i(\tau)\, v'_i(\chi(\tilde\theta); \tau, \tilde\theta_{-i})\, d\tau\big]
$$

. With $v_i = \sum_j v_{ij} x_j$ and $\sum_i v_{ij}(\theta) = \theta_{(1)}$ for every $j$, this writes $L(\chi, M)$ $= \mathbb{E}[\sum_j \mu_j(\tilde\theta)\, \chi_j(\tilde\theta)]$ with

$$\mu_j(\theta) = \theta_{(1)} - \sum_i \Big\{\frac{1 - F_i(\theta_i)}{f_i(\theta_i)} - \frac{F_i(\theta_i)}{f_i(\theta_i)}\bar\Lambda_i(\theta_i)\Big\} v'_{ij}(\theta) - \sum_i \int_{\theta_i}^{p_i} \bar\Lambda_i(\tau)\, v'_{ij}(\tau, \theta_{-i})\, d\tau.$$

*(a) Pointwise optimality.* It suffices that at every profile without ties, with $i^*$ the highest bidder, (a-1) $\mu_{i^*}(\theta) \ge 0$ if some $\theta_i > p_i$ and $\le 0$ otherwise, and (a-2) $\mu_{i^*}(\theta) \ge \mu_j(\theta)$ for all $j$: then $\sum_j \mu_j x_j \le \max\{0, \mu_{i^*}\} = \sum_j \mu_j \bar\chi_j$ for every feasible $x$. For $j = i^*$ only $v'_{i^* i^*} = 1$ enters the braces, and $v'_{ii^*}(\tau, \theta_{-i}) = 1$ exactly when $\tau > \theta_{i^*}$, so

$$\mu_{i^*}(\theta) = \theta_{i^*} - \frac{1 - F_{i^*}(\theta_{i^*})}{f_{i^*}(\theta_{i^*})} + \frac{F_{i^*}(\theta_{i^*})}{f_{i^*}(\theta_{i^*})}\bar\Lambda_{i^*}(\theta_{i^*}) - \sum_i \int_{\theta_{i^*}}^{p_i} \bar\Lambda_i(\tau)\, d\tau.$$

If $\theta_{i^*} \in [p_n, p_{i^*}]$, the first three terms equal $H(\theta_{i^*})$, and $\theta \mapsto H(\theta) - \sum_i \int_\theta^{p_i} \bar\Lambda_i$ has derivative

$$
H'(\theta) + \sum_{i : \theta < p_i} \frac{f_i(\theta)}{F_i(\theta)}[H(\theta) - \nu_i(\theta)] = 0
$$

by property 2, and the value $0$ at $p_1$; by the mean value theorem $\mu_{i^*} = 0$. If $\theta_{i^*} > p_{i^*}$, the third term is $0$; the identity $H(\theta) = \sum_i \int_\theta^{p_i} \bar\Lambda_i$ just shown holds on all of $[p_n, p_1]$, and both sides vanish above $p_1$, so $\mu_{i^*} = \nu_{i^*}(\theta_{i^*}) - H(\theta_{i^*})$ $\ge \nu_{i^*}(p_{i^*}) - H(p_{i^*}) = 0$, as $\nu_{i^*}$ increases and $H$ does not. If $\theta_{i^*} < p_n$, no bidder beats his reserve; the first three terms equal

$$
\nu_{i^*}(\theta_{i^*}) + \frac{F_{i^*}}{f_{i^*}}(\theta_{i^*})\,\frac{f_{i^*}(p_n)}{F_{i^*}(p_n)}[H(p_n) - \nu_{i^*}(p_n)]
$$

, increasing in $\theta_{i^*}$ by (A1), (A2) and $H(p_n) = \nu_n(p_n) \ge \nu_{i^*}(p_n)$ (property 1 and (A3)), and the last term decreases, so $\mu_{i^*}$ increases in $\theta_{i^*}$ up to its value $0$ at $p_n$. For (a-2), with $j \neq i^*$, in the same way

$$\mu_{i^*}(\theta) - \mu_j(\theta) = \Big\{\frac{1 - F_j(\theta_j)}{f_j(\theta_j)} - \frac{F_j(\theta_j)}{f_j(\theta_j)}\bar\Lambda_j(\theta_j)\Big\} v'_{jj}(\theta) + \int_{\theta_{(2)}}^{\theta_{i^*}} \bar\Lambda_j(\tau)\, d\tau,$$

whose integral is nonnegative, and $v'_{jj} \ge 0$. The braces are $\ge 0$: if $\theta_j > p_j$, $\bar\Lambda_j(\theta_j) = 0$; if $\theta_j \in [p_n, p_j]$, they equal $\theta_j - H(\theta_j) \ge p_n - H(p_n) \ge \nu_n(p_n) - H(p_n) = 0$ by properties 3 and 1; and for $\theta_j < p_n$ they are nonincreasing in $\theta_j$ by (A1) and (A2) and $\ge 0$ at $p_n$.

*Robust optimality.* For every auction $\Gamma$, $\inf_{v'} \mathrm{Rev}(\Gamma, v') \le \mathrm{Rev}(\Gamma, v)$ $\le \bar R_n$ by the revelation principle for the fixed procedure $v$ and the bound above, while truthful bidding in $\bar\chi$ survives every resale procedure, so $\mathrm{Rev}(\bar\chi, v') \ge \bar R_n$ for every $v'$ (the source's Lemma 1).

## Depends on

- [Ausubel–Cramton–Vickrey auction](ausubel-cramton-vickrey-auction.md)
- [Virtual valuation](../virtual-value.md)
- [Auctions with unknown resale and the robust revenue problem](auctions-with-unknown-resale-and-the-robust-revenue-problem.md)

## Proof depends on

- [Recursive reserve prices and their shadow-price function](recursive-reserve-prices-and-their-shadow-price-function.md)
- [Expected revenue under Bertrand resale is expected virtual surplus](expected-revenue-under-bertrand-resale-is-expected-virtual-surplus.md)
- [Truthful bidding in an Ausubel–Cramton–Vickrey auction survives any resale](truthful-bidding-in-an-ausubel-cramton-vickrey-auction-survives-any-resale.md)
- [Lebesgue–Stieltjes measure of a monotone right-continuous function](../../../../MeasureTheory/lebesgue-measure/lebesgue-stieltjes-measure-of-a-monotone-right-continuous-function.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)
- [A $1$-Lipschitz function on $[a,b]$ is absolutely continuous with essentially bounded derivative](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/lipschitz-functions/absolutely-continuous-on-interval-and-e.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Mean value theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- Gabriel Carroll and Ilya Segal, "Robustly Optimal Auctions with Unknown Resale Opportunities", Review of Economic Studies 86(4) (2019), 1527–1555, doi:10.1093/restud/rdy041 (advance article 2018), Section 2 (Lemma 1 and the revelation-principle reduction), Section 4.1 (assumptions A1–A3), Section 4.4 (formulas (13)–(14) and the inductive revenue argument), Section 4.5 (Theorem 3, Corollary 2, formulas (15)–(17) and conditions (a)–(b)) and Appendix E (formulas (30)–(33)).
