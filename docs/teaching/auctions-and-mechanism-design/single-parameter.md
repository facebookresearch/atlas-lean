# Single-parameter mechanisms

[Course home](README.md) · Previous: [Foundations](foundations.md) · Next: [Revenue](revenue.md)

When each agent's private information is one number, incentive compatibility has an exact description: allocations must be monotone, and payments are then determined by the allocation up to one constant per agent. Lessons 6–8 prove that description without differentiability, lift it to interim rules for independent bidders, and use it to compute equilibria of first-price and all-pay auctions.

## Lesson 6. Single-parameter characterization

**Objectives.** Prove that the two incentive inequalities between any two types imply monotonicity of the allocation; prove both directions of the envelope characterization with no differentiability or continuity of the allocation; read off the payment formula and the participation consequence.

**Builds on.** Lessons 3 and 5, with [`revelationPrinciple_dominantStrategy`](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/revelation-principle-dominant-strategy.md) and [`QuasilinearMechanism.vickrey`](https://github.com/facebookresearch/atlas-lean/blob/a936e371532d4bdc94018e04e87989ad23ee0e13/MathlibExt/GameTheory/MechanismDesign/QuasilinearMechanism.lean#L285). Reading: Myerson (1981) Lemma 2 and (4.2)–(4.6); Roughgarden, Lecture 3 (Theorem 4.3).

**Model.** An agent with type $t\in[a,b]$, an allocation $Q:\mathbb{R}\to\mathbb{R}$ and a payment $P:\mathbb{R}\to\mathbb{R}$. Reporting $s$ gives utility $tQ(s)-P(s)$; write $U(t)=tQ(t)-P(t)$ for the truthful utility ([`SingleParameter.truthfulUtility`](../../../blueprint/roadmap/GameTheory/mechanism-design/myerson-s-lemma-and-revenue-equivalence/truthful-utility.md)). The mechanism is *incentive compatible on $[a,b]$* if $tQ(s)-P(s)\le U(t)$ for **all** $s,t\in[a,b]$ ([`SingleParameter.IsIncentiveCompatibleOn`](../../../blueprint/roadmap/GameTheory/mechanism-design/myerson-s-lemma-and-revenue-equivalence/is-incentive-compatible-on.md)). In the Bayesian reading, $Q$ and $P$ are interim quantities (Lesson 7); in the dominant-strategy reading they are a bidder's allocation and payment as functions of its own bid with the others' bids fixed.

**Step 1: rewrite the constraint.** $tQ(s)-P(s) = U(s)+(t-s)Q(s)$, so incentive compatibility is

$$U(s)+(t-s)Q(s)\le U(t)\qquad\text{for all } s,t\in[a,b],$$

Myerson's (4.6): [`SingleParameter.isIncentiveCompatibleOn_iff_utility`](../../../blueprint/roadmap/GameTheory/mechanism-design/myerson-s-lemma-and-revenue-equivalence/is-incentive-compatible-on-iff-utility.md), [`SingleParameter.IsIncentiveCompatibleOn.utility_add_mul_le_utility`](../../../blueprint/roadmap/GameTheory/mechanism-design/myerson-s-lemma-and-revenue-equivalence/utility-add-mul-le-utility.md).

**Step 2: monotonicity.** Add the inequality for $(s,t)$ to the one for $(t,s)$: the utilities cancel and $(t-s)(Q(t)-Q(s))\ge0$. So $Q$ is nondecreasing on $[a,b]$: [`SingleParameter.IsIncentiveCompatibleOn.allocation_monotoneOn`](../../../blueprint/roadmap/GameTheory/mechanism-design/myerson-s-lemma-and-revenue-equivalence/allocation-monotone-on.md).

**Step 3: a sandwich.** For $s\le t$ the same two inequalities give

$$(t-s)\,Q(s)\;\le\;U(t)-U(s)\;\le\;(t-s)\,Q(t).$$

**Step 4: the envelope formula without derivatives.** A monotone $Q$ is integrable and $\int_s^t Q$ lies in the same interval $[(t-s)Q(s),(t-s)Q(t)]$. Put $D(v)=U(v)-\int_a^vQ$. Subtracting the two sandwiches,

$$|D(t)-D(s)|\le (Q(t)-Q(s))(t-s)\qquad(a\le s\le t\le b).$$

Cut $[a,t]$ into $n$ equal pieces and add: the right sides sum to at most $(Q(t)-Q(a))(t-a)/n$, which tends to $0$. Hence $D(t)=D(a)$, that is

$$U(t)=U(a)+\int_a^tQ(x)\,dx\qquad(t\in[a,b]),$$

Myerson's (4.3): [`SingleParameter.eq_of_abs_sub_le_mul`](../../../blueprint/roadmap/GameTheory/mechanism-design/myerson-s-lemma-and-revenue-equivalence/eq-of-abs-sub-le-mul.md), [`SingleParameter.IsIncentiveCompatibleOn.envelope_formula`](../../../blueprint/roadmap/GameTheory/mechanism-design/myerson-s-lemma-and-revenue-equivalence/envelope-formula.md). No step used a derivative of $Q$ or of $U$; the jumps of $Q$ are harmless because only the sandwich is used.

**Step 5: the converse.** If $Q$ is monotone and the envelope formula holds, then for $s\le t$, $U(t)-U(s)=\int_s^tQ\ge(t-s)Q(s)$, and for $t<s$, $U(s)-U(t)=\int_t^sQ\le(s-t)Q(s)$; both rearrange to Step 1.

**Theorem 6.1** (Myerson's lemma). *$(Q,P)$ is incentive compatible on $[a,b]$ if and only if $Q$ is nondecreasing on $[a,b]$ and $U(t)=U(a)+\int_a^tQ$ for every $t\in[a,b]$.*

**In Lean.** In the library: [`SingleParameter.isIncentiveCompatibleOn_iff`](https://github.com/facebookresearch/atlas-lean/blob/a936e371532d4bdc94018e04e87989ad23ee0e13/MathlibExt/GameTheory/MechanismDesign/SingleParameter.lean#L219) (the theorem).

**Consequences.**

- *Payment formula:* $P(t)=tQ(t)-\int_a^tQ-U(a)$ ([`SingleParameter.IsIncentiveCompatibleOn.payment_formula`](../../../blueprint/roadmap/GameTheory/mechanism-design/myerson-s-lemma-and-revenue-equivalence/payment-formula.md)). The payment is pinned down by $Q$ and **one** number, $U(a)$. Normalizing $U(a)=0$ is a choice the designer makes; do not impose it unless the problem stipulates it.
- *Participation from the lowest type:* if $Q\ge0$ and $U(a)\ge0$ then $U\ge0$ on $[a,b]$, because $\int_a^tQ\ge0$ ([`SingleParameter.IsIncentiveCompatibleOn.utility_nonneg_of_lowest`](../../../blueprint/roadmap/GameTheory/mechanism-design/myerson-s-lemma-and-revenue-equivalence/utility-nonneg-of-lowest.md)). With $a\le b$ and $Q\ge0$, incentive compatibility plus participation is equivalent to monotonicity, the envelope formula and $U(a)\ge0$ ([`SingleParameter.isIncentiveCompatibleOn_and_utility_nonneg_iff`](../../../blueprint/roadmap/GameTheory/mechanism-design/myerson-s-lemma-and-revenue-equivalence/is-incentive-compatible-on-and-utility-n.md)).
- *Several bidders:* a quasilinear mechanism is dominant-strategy incentive compatible exactly when, for every bidder and every nonnegative profile of the other bids, the bidder's own-bid curves are incentive compatible on every interval $[0,B]$ ([`QuasilinearMechanism.isDSIC_iff_forall_isIncentiveCompatibleOn`](https://github.com/facebookresearch/atlas-lean/blob/a936e371532d4bdc94018e04e87989ad23ee0e13/MathlibExt/GameTheory/MechanismDesign/QuasilinearMechanism.lean#L195)). This slice bridge is how Theorem 6.1 applies to auctions.
- *Normalized payments:* for a monotone curve on $[0,\infty)$, $p(z)=zx(z)-\int_0^zx$ is truthful and charges $0$ for a zero bid ([`myersonPayment`](../../../blueprint/roadmap/GameTheory/mechanism-design/myerson-s-lemma-and-revenue-equivalence/myerson-payment.md), [`myerson_payment_dsic`](../../../blueprint/roadmap/GameTheory/mechanism-design/myerson-s-lemma-and-revenue-equivalence/myerson-payment-dsic.md), [`myerson_payment_zero`](../../../blueprint/roadmap/GameTheory/mechanism-design/myerson-s-lemma-and-revenue-equivalence/myerson-payment-zero.md)). For a step curve it is the sum of the breakpoints passed, weighted by their jumps ([`myersonPayment_eq_sum_of_step`](../../../blueprint/roadmap/GameTheory/mechanism-design/myerson-s-lemma-and-revenue-equivalence/myerson-payment-eq-sum-of-step.md)).

**Boundary cases.** (i) Replacing $P$ by $P+k$ leaves every incentive inequality unchanged, since both sides drop by $k$, but changes $U(a)$ by $-k$ and the seller's revenue by $+k$. Truthfulness alone never determines revenue. (ii) For a threshold allocation $Q=\mathbf 1[\,\cdot\ge c\,]$, setting $Q(c)=0$ instead of $1$ is also monotone and gives the same payments except at $c$, where the agent is indifferent; the tie at the threshold is not determined by incentive compatibility.

**Formal anchors.** [`SingleParameter.isIncentiveCompatibleOn_iff`](../../../blueprint/roadmap/GameTheory/mechanism-design/myerson-s-lemma-and-revenue-equivalence/is-incentive-compatible-on-iff.md). Statement pages [Critical bid of a binary monotone allocation rule](../../../blueprint/roadmap/GameTheory/mechanism-design/single-parameter-auctions/critical-bid-of-a-binary-monotone-allocation-rule.md) and [Critical-bid mechanisms are truthful and coincide with Myerson payments](../../../blueprint/roadmap/GameTheory/mechanism-design/single-parameter-auctions/critical-bid-mechanisms-are-truthful-and-coincide-with-myerson-payments.md).

**Exercises.** [6.1 Integrating a step](problem-sets.md#exercise-61-integrating-a-threshold-step), [6.2 The critical bid](problem-sets.md#exercise-62-recovering-the-critical-bid), [6.3 Translation and the tie](problem-sets.md#exercise-63-boundary-translation-and-the-tie-at-the-threshold).

## Lesson 7. Interim assignment and revenue equivalence

**Objectives.** Form interim allocations and payments by integrating against the opponents' true product law; derive that two Bayesian incentive-compatible mechanisms with the same interim allocations and the same lowest-type utilities raise the same expected revenue; see why independence and the boundary constant cannot be dropped.

**Builds on.** Lessons 2 and 6, with [`interimUtility`](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/interim-utility.md) and [`SingleParameter.IsIncentiveCompatibleOn.payment_formula`](../../../blueprint/roadmap/GameTheory/mechanism-design/myerson-s-lemma-and-revenue-equivalence/payment-formula.md). Reading: Myerson (1981) (4.1), (4.10)–(4.12) and the Corollary; AGT §9.6.3 and Theorem 9.46.

**Model.** Finitely many bidders. Bidder $i$'s value has a density $f_i$ that is continuous and strictly positive on $[a_i,b_i]$, $a_i<b_i$, and integrates to $1$ there ([`SingleParameter.valueLaw`](../../../blueprint/roadmap/GameTheory/mechanism-design/optimal-auctions-and-virtual-valuations/value-law.md), [`SingleParameter.isProbabilityMeasure_valueLaw`](../../../blueprint/roadmap/GameTheory/mechanism-design/optimal-auctions-and-virtual-valuations/is-probability-measure-value-law.md)). Values are independent: the profile law is the product $\mu=\bigotimes_i F_i$. An ex-post mechanism is an allocation rule $p(t)\in[0,1]^n$ and a payment rule $x(t)\in\mathbb{R}^n$.

**Interim rules.** Bidder $i$'s interim allocation and payment at report $s$ are

$$Q_i(s)=\int p_i(s,t_{-i})\,dF_{-i}(t_{-i}),\qquad P_i(s)=\int x_i(s,t_{-i})\,dF_{-i}(t_{-i}),$$

Myerson's (4.1). The library writes them as integrals over the whole profile law with coordinate $i$ overwritten by $s$ ([`SingleParameter.interimAlloc`](../../../blueprint/roadmap/GameTheory/mechanism-design/optimal-auctions-and-virtual-valuations/interim-alloc.md), [`SingleParameter.interimPayment`](../../../blueprint/roadmap/GameTheory/mechanism-design/optimal-auctions-and-virtual-valuations/interim-payment.md)). For a product law the overwritten factor has mass one and integrates out. A payment slice that is not integrable has Bochner integral $0$, which is why the theorems below assume integrability of **each legal own-report slice** $t\mapsto x_i(s,t_{-i})$, $s\in[a_i,b_i]$, as well as joint integrability. The mechanism is Bayesian incentive compatible when each $(Q_i,P_i)$ is incentive compatible on $[a_i,b_i]$ in the sense of Lesson 6.

**Theorem 7.1** (revenue equivalence, interim form). *Two Bayesian incentive-compatible mechanisms on the same product law, with measurable allocations in $[0,1]$, payments integrable jointly and on every legal own-report slice, equal interim allocations $Q_i$ for every bidder, and equal lowest-type utilities $U_i(a_i)$, have the same interim payments and the same expected revenue.*

**In Lean.** In the library: [`SingleParameter.integral_sum_payment_eq_of_interimAlloc_eqOn`](https://github.com/facebookresearch/atlas-lean/blob/a936e371532d4bdc94018e04e87989ad23ee0e13/MathlibExt/GameTheory/MechanismDesign/InterimRevenueEquivalence.lean#L180) (the same expected revenue, for continuous positive densities); [`SingleParameter.payment_eqOn_of_allocation_eqOn`](https://github.com/facebookresearch/atlas-lean/blob/a936e371532d4bdc94018e04e87989ad23ee0e13/MathlibExt/GameTheory/MechanismDesign/InterimRevenueEquivalence.lean#L99) (the same interim payments).

*Proof idea.* (1) By the payment formula of Lesson 6, $P_i(s)=sQ_i(s)-\int_{a_i}^sQ_i-U_i(a_i)$, so equal $Q_i$ and $U_i(a_i)$ give equal $P_i$ on $[a_i,b_i]$. (2) Expected payment of bidder $i$ equals $\int P_i\,dF_i$. Write $\mu=F_i\otimes\mu_{-i}$. The map that replaces coordinate $i$ of a profile by an independent draw $s\sim F_i$ sends $\mu\otimes F_i$ to $\mu$, because the coordinates are independent, so $\int x_i\,d\mu=\int\!\big(\int x_i(s,t_{-i})\,d\mu_{-i}(t_{-i})\big)\,dF_i(s)$ by Fubini, which joint integrability allows; the inner integral is $P_i(s)$. Joint integrability gives this identity. Slice integrability at every legal report makes each $P_i(s)$ a genuine expected payment, so the incentive constraints, which quantify over every report, are about real payments. (3) Sum over bidders. Nothing in the argument compares the two ex-post allocations; they may differ at every profile.

The library's expected-revenue theorem [`SingleParameter.integral_sum_payment_eq_of_truthfulUtility_eq`](../../../blueprint/roadmap/GameTheory/mechanism-design/optimal-auctions-and-virtual-valuations/integral-sum-payment-eq-of-truthful-util.md) assumes a **common ex-post** allocation rule. Theorem 7.1 removes that assumption (proof above); Exercise 7.3 is an instance. The one-bidder form, [`SingleParameter.setIntegral_payment_eq`](../../../blueprint/roadmap/GameTheory/mechanism-design/myerson-s-lemma-and-revenue-equivalence/set-integral-payment-eq.md), already needs only the common interim curve and equal payments at the lowest type.

**Boundary cases.**

- *Equal assignment is not enough.* Charging every bidder an extra constant $k$ keeps every interim allocation and incentive constraint, lowers each $U_i(a_i)$ by $k$, and raises revenue by $nk$.
- *Independence matters.* Under correlated values the interim allocation must integrate against the **conditional** law of the opponents given the bidder's own value. Using the unconditional marginal instead gives a different number (Exercise 7.3(b) has $3/5$ against $3/4$), and with correlation the seller can sometimes extract the full surplus; see Myerson (1981) §7 and the statement page on Crémer–McLean below.

**Formal anchors.** [`SingleParameter.payment_eqOn_of_isIncentiveCompatibleOn`](../../../blueprint/roadmap/GameTheory/mechanism-design/myerson-s-lemma-and-revenue-equivalence/payment-eq-on-of-is-incentive-compatible.md), [`SingleParameter.integral_sum_payment_eq`](../../../blueprint/roadmap/GameTheory/mechanism-design/optimal-auctions-and-virtual-valuations/integral-sum-payment-eq.md). Statement page [Crémer–McLean full surplus extraction with correlated types](../../../blueprint/roadmap/GameTheory/mechanism-design/single-parameter-auctions/cr-mer-mclean-full-surplus-extraction-with-correlated-types.md).

**Exercises.** [7.1 Interim payment for $Q(t)=t$](problem-sets.md#exercise-71-the-interim-payment-for-qtt), [7.2 Different receipts, same interim rule](problem-sets.md#exercise-72-different-realized-receipts-with-the-same-interim-rule), [7.3 Different ex-post rules; correlation](problem-sets.md#exercise-73-boundary-different-ex-post-rules-and-correlated-values).

## Lesson 8. Order statistics and bid shading

**Objectives.** Derive the distribution function of the $k$-th smallest of independent values from a binomial tail; derive the symmetric equilibria of the first-price and all-pay auctions with independent uniform values and verify that no unilateral bid in the **entire** legal bid space is profitable; compute their expected revenue and see that equal expected revenue does not mean equal receipts at a profile.

**Builds on.** Lessons 5–7, with [`QuasilinearMechanism.vickrey`](https://github.com/facebookresearch/atlas-lean/blob/a936e371532d4bdc94018e04e87989ad23ee0e13/MathlibExt/GameTheory/MechanismDesign/QuasilinearMechanism.lean#L285), [`SingleParameter.IsIncentiveCompatibleOn.payment_formula`](../../../blueprint/roadmap/GameTheory/mechanism-design/myerson-s-lemma-and-revenue-equivalence/payment-formula.md) and [`SingleParameter.integral_sum_payment_eq`](../../../blueprint/roadmap/GameTheory/mechanism-design/optimal-auctions-and-virtual-valuations/integral-sum-payment-eq.md). Reading: AGT §9.6.2 (two bidders); Krishna, *Auction Theory*, Chapter 2; Krishna and Morgan (1997) §4, Theorem 2 and equation (11), specialized to independent private values.

**Order statistics.** Let $X_1,\dots,X_n$ be independent with $\Pr[X_j\le x]=p$ for all $j$. The $k$-th smallest is at most $x$ exactly when at least $k$ of the $X_j$ are, so

$$\Pr[X_{(k)}\le x]=\sum_{l=k}^{n}\binom{n}{l}p^l(1-p)^{n-l}.$$

Library: [`ProbabilityTheory.measureReal_orderStatistic_le`](https://github.com/facebookresearch/atlas-lean/blob/a936e371532d4bdc94018e04e87989ad23ee0e13/MathlibExt/Probability/Distributions/BetaOrderStatistic.lean#L127) (stated with a $0$-based index, so $k=i+1$). For uniform values on $[0,1]$, $X_{(k)}$ has the beta law $\mathrm{Beta}(k,n-k+1)$ ([`ProbabilityTheory.hasLaw_orderStatistic_betaMeasure`](https://github.com/facebookresearch/atlas-lean/blob/a936e371532d4bdc94018e04e87989ad23ee0e13/MathlibExt/Probability/Distributions/BetaOrderStatistic.lean#L268)), with mean $k/(n+1)$. At every profile the Vickrey price [`vickreyPrice`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/vickrey-price.md) is the highest bid among the winner's opponents, which is the second-highest bid, the order statistic $X_{(n-1)}$ (index $n-2$ in the library's $0$-based count). Its law is $\mathrm{Beta}(n-1,2)$, with mean $(n-1)/(n+1)$, so truthful Vickrey revenue is $(n-1)/(n+1)$.

**Deriving the bids.** Suppose a symmetric equilibrium uses an increasing bid function, so the highest value wins. Then $Q(t)=t^{n-1}$, and Lesson 6 with $U(0)=0$ gives the interim payment $P(t)=tQ(t)-\int_0^tQ=t^n-\tfrac{t^n}n=\tfrac{n-1}n\,t^n$. In the all-pay auction every bidder pays its bid, so $\beta_{AP}(t)=P(t)=\tfrac{n-1}n\,t^n$. In the first-price auction only the winner pays, so $\beta_{FP}(t)\,Q(t)=P(t)$ and $\beta_{FP}(t)=\tfrac{n-1}n\,t$. The derivation assumes such an equilibrium exists; Theorems 8.1 and 8.2 check the two candidates against every legal bid.

**Theorem 8.1** (first price). *With $n\ge2$ bidders and values independent and uniform on $[0,1]$, $\beta(t)=\frac{n-1}{n}t$ is a symmetric Bayes–Nash equilibrium among all nonnegative bids.*

**In Lean.** In the library: [`firstPrice_bayesNash_uniform`](https://github.com/facebookresearch/atlas-lean/blob/a936e371532d4bdc94018e04e87989ad23ee0e13/MathlibExt/GameTheory/MechanismDesign/AuctionFormats.lean#L489) (the theorem, against every nonnegative deviation).

*Proof.* Suppose the others bid $\beta$; their bids are atomless and lie in $[0,\frac{n-1}{n}]$, so ties have probability zero. A bid $b\in[0,\frac{n-1}{n}]$ wins with probability $\Pr[\max_{j\ne i}t_j< \frac{n}{n-1}b]=(\frac{nb}{n-1})^{n-1}$; a bid above $\frac{n-1}{n}$ wins with probability one. On the first range the utility is $(t-b)(\frac{nb}{n-1})^{n-1}$; its derivative in $b$ is proportional to $b^{n-2}\big((n-1)(t-b)-b\big)$, positive below $b=\frac{n-1}{n}t$ and negative above, so the maximum on that range is at $\beta(t)$, with utility $t^n/n$. On the second range the utility is $t-b<t-\frac{n-1}{n}$, and $g(t)=t^n/n-t+\frac{n-1}{n}$ satisfies $g(1)=0$ and $g'(t)=t^{n-1}-1\le0$, so $g\ge0$ on $[0,1]$: no bid above the equilibrium range beats $\beta(t)$. The bid $0$ wins with probability zero.

The [`QuasilinearMechanism.firstPrice_not_isDSIC`](https://github.com/facebookresearch/atlas-lean/blob/a936e371532d4bdc94018e04e87989ad23ee0e13/MathlibExt/GameTheory/MechanismDesign/QuasilinearMechanism.lean#L457) result shows that truthful bidding is not dominant; it says nothing about equilibrium. The equilibrium itself is the statement page [Bayes–Nash equilibrium of the first-price auction with uniform values](../../../blueprint/roadmap/GameTheory/mechanism-design/single-parameter-auctions/bayes-nash-equilibrium-of-the-first-price-auction-with-uniform-values.md).

**Theorem 8.2** (all pay). *Under the same assumptions, $\beta_{AP}(t)=\frac{n-1}{n}t^n$ is a symmetric Bayes–Nash equilibrium of the auction in which every bidder pays its bid and the highest bid wins.*

**In Lean.** In the library: [`allPay_bayesNash_uniform`](https://github.com/facebookresearch/atlas-lean/blob/a936e371532d4bdc94018e04e87989ad23ee0e13/MathlibExt/GameTheory/MechanismDesign/AuctionFormats.lean#L552) (the theorem).

*Proof.* A bid $b\in[0,\frac{n-1}{n}]$ equals $\beta_{AP}(s)$ for $s=(\frac{nb}{n-1})^{1/n}$ and wins with probability $s^{n-1}$, so the utility is $ts^{n-1}-\frac{n-1}{n}s^n$, whose derivative in $s$ is $(n-1)s^{n-2}(t-s)$: the maximum is at $s=t$, with utility $t^n/n$. Bids above $\frac{n-1}{n}$ win surely and cost more than the bid $\frac{n-1}{n}$, which already wins surely.

**Revenue.** First price: $\frac{n-1}{n}\,\mathbb{E}[\max_jt_j]=\frac{n-1}{n}\cdot\frac{n}{n+1}$. All pay: $n\,\mathbb{E}[\frac{n-1}{n}t^n]=\frac{n-1}{n+1}$. Both equal the Vickrey revenue $\frac{n-1}{n+1}$, as Lesson 7 predicts: all three allocate to the highest value and give value $0$ utility $0$. They do **not** collect the same amount at a given profile. With two bidders at $(1/4,1)$ the receipts are $1/4$ (second price), $1/2$ (first price) and $1/32+1/2=17/32$ (all pay), and the losing all-pay bidder ends with $-1/32$ although its interim utility is $+1/32$.

**Formal anchors.** [`QuasilinearMechanism.firstPrice`](https://github.com/facebookresearch/atlas-lean/blob/a936e371532d4bdc94018e04e87989ad23ee0e13/MathlibExt/GameTheory/MechanismDesign/QuasilinearMechanism.lean#L424), [`IsBayesNash`](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/is-bayes-nash.md) (finite type sets only; Theorems 8.1 and 8.2 have continuous types). Statement page [Bayes–Nash equilibrium of the first-price auction with uniform values](../../../blueprint/roadmap/GameTheory/mechanism-design/single-parameter-auctions/bayes-nash-equilibrium-of-the-first-price-auction-with-uniform-values.md).

**Exercises.** [8.1 Win probability for any bid](problem-sets.md#exercise-81-the-win-probability-of-an-arbitrary-bid), [8.2 Losing bids in two formats](problem-sets.md#exercise-82-a-losing-all-pay-bid-and-a-losing-first-price-bid), [8.3 Zero, ties and large bids](problem-sets.md#exercise-83-boundary-zero-ties-and-out-of-range-bids).

[Course home](README.md) · Previous: [Foundations](foundations.md) · Next: [Revenue](revenue.md)
