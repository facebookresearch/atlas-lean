# Multi-parameter revenue-optimal auctions

In a market for two goods, what can a seller gain by pricing *options* rather than pricing goods? One buyer in the closing exercise pays an expected 3 under the best separate item prices and 3 under the best price for the pair. A menu containing a lottery earns 25/8. Yet this is not an example in which randomness is necessary: a different, deterministic menu earns 7/2, and a short dual certificate rules out doing any better. The second buyer changes what must be proved, not just what is averaged.

**Audience and entry problem.** This fourteen-week graduate course assumes finite probability, elementary measure-theoretic integration for the general distribution results, and linear programming duality. Before week 1, derive the expected payment at price 2 when a value is equally likely to be 1 or 2. Buying at equality gives 1; rejecting at equality gives 0. Keep the convention visible in every benchmark.

**How to use the course.** Work the three tasks each week before reading the answers. A checks a calculation, B requires a derivation, and C asks for a counterexample to a stronger claim. Submit the formula and hypotheses, a proof or checked Lean term where requested, and a separate sentence saying which assumption your counterexample breaks. The [proof matrix](multi-parameter-revenue-optimal-auctions-proofs.md) links each week to exact declarations, readings, and its companion Lean code. DSIC means dominant-strategy incentive compatibility; IR means individual rationality; BIC means Bayesian incentive compatibility. Transfers are positive when paid to the seller.

**Conventions.** Items have capacity one. A reported outcome is a lottery over complete feasible assignments, with no externalities. Incentive and participation comparisons average mechanism coins unless explicitly described as realized. A finite menu uses utility, then greatest payment, then the greatest label in a fixed order. Outside utility and price are zero. The separate/bundle benchmarks use nonnegative posted prices for one buyer and the scalar rules of week 11 for two buyers. An optimum is a supremum unless attainment is proved.

[1. Laws of types](#week-1-laws-of-types) · [2. Draws versus marginals](#week-2-draws-versus-marginals) · [3. Posted-price benchmarks](#week-3-posted-price-benchmarks) · [4. Menus and taxation](#week-4-menus-and-taxation) · [5. Cycle inequalities](#week-5-cycle-inequalities) · [6. The scalar comparison](#week-6-the-scalar-comparison) · [7. Finite profile LP](#week-7-finite-profile-lp) · [8. Certifying a maximum](#week-8-certifying-a-maximum) · [9. How many menu entries](#week-9-how-many-menu-entries) · [10. Two independent goods](#week-10-two-independent-goods) · [11. Benchmark classes](#week-11-benchmark-classes) · [12. Implement the capstone](#week-12-implement-the-capstone) · [13. Menu size and the research frontier](#week-13-menu-size-and-the-research-frontier) · [14. Replication](#week-14-replication)

## Week 1: Laws of types

A type for two additive goods is a vector $(v_1,v_2)$; for general preferences it is a normalized monotone function on bundles. A profile assigns one type to each buyer. Work from a joint probability table rather than multiplying entries by default. For the capstone distribution, $P(v_1=3)=P(v_2=3)=1/2$ but $P(v_1=v_2=3)=1/2$, not $1/4$.

**Prerequisites.** None; finite products, sums and indicators. [Lean sources](multi-parameter-revenue-optimal-auctions-proofs.md#week-1).

**Objectives.** Read a joint mass table, compute an event probability at the buyer level, and recover its marginal. Distinguish independence across buyers from independence across coordinates. Read HN-I §2 and CDW §2.

1. **Calculation.** Label the first buyer's three types $A=(2,0)$, $B=(0,2)$, $H=(3,3)$, with masses $1/4,1/4,1/2$. Adjoin a second buyer whose two binary indicators are independent fair coins. Find $P(H,11)$.
2. **Derivation.** Sum over all four types of the second buyer and recover every cell of the first buyer's joint law. Use indicators for whether a coordinate equals 3; the two low types both project to $(0,0)$.
3. **Counterexample.** Refute “independent buyers imply independent coordinates.” Compare $P(V_1=V_2=3)$ with the product of its two marginals after adjoining the second buyer.

**Solutions.** A: $1/2\cdot1/4=1/8$. B: multiply each cell by the four second-buyer masses and sum; the multiplier is $4\cdot1/4=1$. C: the high-high cell has mass $1/2$, whereas its two marginals multiply to $1/4$. The high indicator is Bernoulli as a pair of identical coordinates, not a pair of independent Bernoulli draws.

**Checked solutions:** [A](examples/RevenueAuctionFoundations.lean#L33), [B](examples/RevenueAuctionFoundations.lean#L37), [C](examples/RevenueAuctionFoundations.lean#L42).

## Week 2: Draws versus marginals

Every realization assigns an item to at most one buyer; leaving it unsold is feasible. Define $q_{ij}$ by taking the probability of the event that buyer $i$ gets good $j$. Prove by exchanging two finite sums that the expected value of an additive buyer is $\sum_j v_{ij} q_{ij}$, without assuming independent allocation coins.

**Prerequisites.** Week 1; `ThreeTypeRevenue.jointMass` and `ThreeTypeRevenue.jointMass_sum`. [Lean sources](multi-parameter-revenue-optimal-auctions-proofs.md#week-2).

**Objectives.** Represent a feasible allocation by an optional owner for every item. Evaluate point masses and then project a joint lottery; identify where additivity enters. Read HN-I §2 and ABHM §2.

1. **Calculation.** A buyer with values 2 and 3 receives only the first good with certainty. Calculate expected value using the two marginals.
2. **Derivation.** Exchange the two finite sums to turn expected additive value into a marginal formula. Prove $\sum_i q_{ij}\le1$ without an independence assumption; account for the missing mass.
3. **Counterexample.** Define a normalized monotone value that is 1 only for the pair. Find two feasible laws with equal marginals that have unequal expected values.

**Solutions.** A: $(q_1,q_2)=(1,0)$ gives 2. B: expand each bundle value as $\sum_j v_{ij}\mathbf{1}\{j\text{ goes to }i\}$ and interchange sums. Summing ownership probabilities across bidders leaves out exactly the probability of no owner. C: all-or-none and one-of-two give each marginal $1/2$; only the former ever supplies both goods, so the expectations are $1/2$ and 0.

**Checked solutions:** [A](examples/RevenueAuctionFoundations.lean#L51), [B](examples/RevenueAuctionFoundations.lean#L62), [C](examples/RevenueAuctionFoundations.lean#L69).

## Week 3: Posted-price benchmarks

Derive $r(p)=pP(V\ge p)$ from the take-it-or-leave-it decision. On finite support, if there is a supported value at or above a positive price, raise the price to the smallest such value without changing which types buy. A supported price stays unchanged because a buyer buys at equality. Above the largest supported value, revenue is zero. For additive types and simultaneous separate sales $\mathrm{SREV}=\sum_j\sup_p pP(V_j\ge p)$; this identity uses linearity, not independence. A pure bundle has value $\sum_j V_j$, so $\mathrm{BREV}=\sup_p pP(\sum_j V_j\ge p)$. OPT ranges over all feasible truthful, individually rational mechanisms of the stated model, not just these prices.

**Prerequisites.** Weeks 1–2; `AllocationLottery.expectedValue_ofAdditive`. [Lean sources](multi-parameter-revenue-optimal-auctions-proofs.md#week-3).

**Objectives.** Distinguish an attainable posted-price revenue, the best revenue in a price class, and the optimum over truthful mechanisms. Reduce finite price search to zero and support prices. Read HN-I §§1–2, including §1 note 3 on equality.

1. **Calculation.** For a scalar buyer with fair values 1 and 2, compute the revenue at price 2 with both inclusive and strict tails.
2. **Derivation.** For two fair independent $\{1,2\}$ values, use the support-price reduction to certify the two benchmark optima, not just a useful bundle price.
3. **Counterexample.** Replace the values by $\{0,1\}$ and refute the claim that BREV always dominates SREV. Certify both optima.

**Solutions.** A: inclusive demand gives 1; strict demand gives 0. B: each item's prices 1 and 2 earn 1. The possible positive sum prices are 2, 3, 4 with revenues $2,9/4,1$. C: each item earns $1/2$ at 1, and bundle prices 1 and 2 earn $3/4$ and $1/2$. The reversal is between optima. Zero is a candidate even for an all-zero law. For nonadditive values a buyer chooses a subset from the item-price menu; only in the additive case does the payment reduce to the sum of marginal posted payments.

**Checked solutions:** [A](examples/RevenueAuctionFoundations.lean#L86), [B](examples/RevenueAuctionFoundations.lean#L113), [C](examples/RevenueAuctionFoundations.lean#L121).

## Week 4: Menus and taxation

Fix the opponents' reports. The attainable outcomes and their prices form the buyer's menu. Two reports inducing the same outcome cannot require different prices under DSIC: comparing each report against the other bounds the price difference in both directions. Work with the [taxation principle](../../blueprint/roadmap/GameTheory/mechanism-design/dsic-characterizations/taxation-principle.md), not an unrestricted maximum over outcomes no report can induce. A finite one-buyer menu maximizes utility, then expected payment, then the greatest label in a fixed order. A free, valueless outside option enforces IR.

**Prerequisites.** Weeks 2–3; `AllocationLottery.expectedValue_ofAdditive`, `FiniteMonopolyRevenue.postedPrice_incentiveCompatible`. [Lean sources](multi-parameter-revenue-optimal-auctions-proofs.md#week-4).

**Objectives.** Read a fixed-rival menu as the range of attainable outcomes. Construct a direct implementation and distinguish DSIC in expected utility from truthfulness at every coin outcome. Read HN-C §§3.1–3.3 and Nisan §9.5.1, Proposition 9.27.

1. **Calculation.** At values 3 and 4 choose among opt-out, half-service at 1 and full service at 3; show both paid utilities.
2. **Derivation.** Implement this menu directly for scalar values with a zero outside option. Prove DSIC and IR. Explain why adding a duplicate allocation at a higher price cannot make that label win.
3. **Counterexample.** At value 2, offer the entire service at 2 with label 0 and opt-out with label 1. Refute “breaking utility ties by label first gives the same payments.”

**Solutions.** A: utilities of the paid options are $(1/2,0)$ and $(1,1)$. At 4 choose the higher payment 3. B: a deviating report can only select an offered entry, and truth selects a utility maximum including opt-out. A duplicate outcome at a strictly higher price has strictly lower utility. C: both options give zero utility; payment-first selects 0 (payment 2), while label-first selects 1 (payment 0). Residual order applies only after both numerical keys agree.

**Checked solutions:** [A](examples/RevenueAuctionFoundations.lean#L142), [B](examples/RevenueAuctionFoundations.lean#L148), [C](examples/RevenueAuctionFoundations.lean#L159).

## Week 5: Cycle inequalities

Derive the cycle sum by adding truthful-deviation inequalities along a closed chain until transfers cancel. Length two gives weak monotonicity. For the converse of Rochet’s characterization (Ashlagi et al., *Monotonicity and Implementability*, Theorem 1), use a payment potential whose differences satisfy each directed edge constraint. Their Theorem 4, derived from Rockafellar, states a related characterization in terms of the buyer’s truthful utility. Do not silently replace cycles by pairs on a finite nonconvex domain. Use rows $(2,0,3),(3,2,0),(0,3,2)$ for types 0, 1, 2, each assigned their diagonal alternative.

**Prerequisites.** Week 4; `FiniteMenu.direct_isDominantStrategyIncentiveCompatible`, `Taxation.taxationPrinciple_iff`. [Lean sources](multi-parameter-revenue-optimal-auctions-proofs.md#week-5).

**Objectives.** Turn IC rows into edge costs, explain the payment potential in the converse, and distinguish arbitrary domains from domains where two-cycle tests suffice. Read ABHM §2, equations (2)–(3) and Theorem 1 (Rochet).

1. **Calculation.** For the displayed matrix, compute truthful-minus-swapped total value for each distinct pair.
2. **Derivation.** For a cyclically monotone rule with opponents fixed, prove that the infimum of costs of paths from an anchor to a report gives a payment potential. In particular, prove a finite lower bound on the infimum and the edge inequality without assuming shortest paths exist.
3. **Counterexample.** Find the cycle missed by every pair test and show that no transfer vector can repair it.

**Solutions.** A: each pair has truthful value 4 and swapped value 3, so the margin is $+1$. B: with $w(a,b)=v_b(f(b))-v_b(f(a))$, truthfulness is $p_b-p_a\le w(a,b)$. The direct path bounds the infimum from above; the return edge $b\to\text{anchor}$ closes every candidate path and gives a lower bound. Appending $a\to b$ gives $p_b\le p_a+w(a,b)$ by the infimum property. C: the deviations $1\to0$, $2\to1$, $0\to2$ gain 1 each, so the cycle $0\to1\to2\to0$ has cost $-3$. Adding the three IC inequalities cancels every transfer and forces $0\le-3$.

**Checked solutions:** [A](examples/RevenueAuctionImplementation.lean#L33), [B](examples/RevenueAuctionImplementation.lean#L38), [C](examples/RevenueAuctionImplementation.lean#L46).

## Week 6: The scalar comparison

Sort the nonnegative supported values $s_1<\cdots<s_k$. Write $x_j,p_j$ for allocation probability and expected payment at the $j$th report, with $x_0=0$. Pairwise IC forces $x_j$ nondecreasing. Lowest-type IR and the downward adjacent IC inequalities imply $p_j\le\sum_{h\le j}s_h(x_h-x_{h-1})$. Multiply by the type probabilities and exchange sums. Revenue is bounded by a mixture of the posted-price revenues, of total mixture weight at most 1. Pick a maximizing price to attain the bound.

**Prerequisites.** Weeks 3–4; `FiniteMonopolyRevenue.postedRevenue`, `FiniteMenu.direct_utility_nonneg`. [Lean sources](multi-parameter-revenue-optimal-auctions-proofs.md#week-6).

**Objectives.** Derive monotonicity and a discrete threshold mixture from IC; locate the IR row used in the telescope; certify scalar posted-price optimality on the specified support. Read HN-I §2.

1. **Calculation.** Find the revenues at both positive supported prices when values $0,2,3$ have probabilities $1/4,1/4,1/2$, respectively.
2. **Derivation.** Bound revenue for every feasible DSIC/IR rule on those reports, including fractional allocations and signed payments. Use successive allocation jumps; do not assume a continuum of reports between support points.
3. **Counterexample.** Remove only IR and give a truthful feasible mechanism with revenue strictly larger than the best posted price.

**Solutions.** A: $2(1/4+1/2)=3(1/2)=3/2$. B: weights $x_j-x_{j-1}$ are nonnegative and sum to $x_k\le1$. The downward constraints and lowest-type IR give the displayed payment bound; summing gives the uniform bound $3/2$. Inclusive posts at 2 or 3 attain it. C: give no service and charge 2 to every report. All IC comparisons are equalities, revenue is 2, and every truthful utility is $-2$.

**Checked solutions:** [A](examples/RevenueAuctionImplementation.lean#L73), [B](examples/RevenueAuctionImplementation.lean#L78), [C](examples/RevenueAuctionImplementation.lean#L93).

## Week 7: Finite profile LP

The variables are lottery weights $x_{r,a}\ge0$ over actual feasible assignments $a$ after each report profile $r$, with $\sum_a x_{r,a}=1$, and payments $p_{ir}$. Write $U_i(t_i;r)=\sum_a x_{r,a}v_i(t_i,a)-p_{ir}$. Pointwise DSIC compares the two outcomes $r=t$ and $r=(s_i,t_{-i})$ for every type, report and opponents' profile. Profilewise IR requires $U_i(t_i;t)\ge0$. For BIC or interim IR use the weights $P(t_i,t_{-i})$ of the *truthful type's* slice on both sides. Division by $P(t_i)$ gives the usual conditional expectation only when that mass is positive. Revenue is $\sum_tP(t)\sum_i p_{it}$. Read Cai, Devanur and Weinberg, §3, Figs. 1–2: their feasible reduced forms are not arbitrary independently chosen marginal probabilities.

**Prerequisites.** Weeks 2, 4; `disjoint_allocationBundle`, `FiniteMenu.direct_isDominantStrategyIncentiveCompatible`. [Lean sources](multi-parameter-revenue-optimal-auctions-proofs.md#week-7).

**Objectives.** Write typed LP columns for whole feasible allocations and bidder payments. Reconstruct a lottery from simplex rows, preserving objective and constraints in both directions. Distinguish DSIC/profilewise IR from BIC/interim IR.

1. **Calculation.** One buyer has one report, value 2 for the item, and receives a half chance at price 1. Write and evaluate the truthful utility row.
2. **Derivation.** Construct the sampler using the two probability columns, recover the starting LP point, and check its expected revenue under the unit mass prior. Explain what changes when taking a joint-prior interim row.
3. **Counterexample.** Try to give each of two bidders the sole item with probability one. Prove no simplex point couples those marginals.

**Solutions.** A: the probability columns have coefficients 0 and 2 and the payment column coefficient $-1$, giving $0(1/2)+2(1/2)-1=0$. B: the normalized columns define a lottery; reading its weights and payments gives back the point and the objective 1. Joint-prior interim IC uses one *true-type* slice for both truth and deviation, and a null slice contributes zero, not a dividing-by-zero conditional term. C: the weights on the two distinct owners already sum to 2 before adding the nonnegative unassigned weight. A positive interim quantity is feasible only if there is a compatible joint lottery.

**Checked solutions:** [A](examples/RevenueAuctionImplementation.lean#L120), [B](examples/RevenueAuctionImplementation.lean#L124), [C](examples/RevenueAuctionImplementation.lean#L134).

## Week 8: Certifying a maximum

A feasible menu gives a lower bound; a verified upper bound for *every* feasible mechanism turns equality into an optimum. Let $A=(2,0),B=(0,2),H=(3,3)$ and use the capstone probabilities. Write the low-type allocations $(a,b),(c,d)$ and their payments $p_A,p_B$. Low-type IR yields $p_A\le2a,p_B\le2d$. High-type IC against each low report gives $p_H\le 6-3a-3b+p_A$ and $p_H\le6-3c-3d+p_B$. Hence $4R=p_A+p_B+2p_H\le12+a+d-3b-3c\le14$. Price either singleton at 2 and the bundle at 5, with opt-out. Each low type pays 2 and the high type pays 5 by the seller's tie rule: $R=7/2$. The certificate does not require uniqueness.

**Prerequisites.** Weeks 6–7; `FiniteMonopolyRevenue.exists_optimal_postedMechanism`, `FiniteRevenueProgram.exists_exPostFeasible_revenue_iff`. [Lean sources](multi-parameter-revenue-optimal-auctions-proofs.md#week-8).

**Objectives.** Check an upper certificate by nonnegative weighting of inequality rows and signed weighting of equality rows. Pair it with a feasible witness; know which constraints an invalid witness breaks.

1. **Calculation.** One type values the only outcome at 2. Use the IR row and mass equality to certify a bound of 2 without asking an LP solver to find multipliers.
2. **Derivation.** Derive the upper bound $7/2$ for every feasible truthful IR rule on the three-type law, then check the deterministic witness that attains it.
3. **Counterexample.** Keep the allocation and charge $(2,2,6)$ instead. Check capacity, IR and revenue; give a profitable high-type deviation.

**Solutions.** A: if $q=1$ and $p-2q\le0$, give the inequality weight 1 and the mass equality coefficient 2; the resulting objective is $p\le2$. B: add the two high-to-low IC rows to the low-type payment bounds as above, then use $a,d\le1$ and $b,c\ge0$. The feasible $(2,2,5)$ witness meets the upper bound. C: revenue is 4 and all three types get zero truthful utility; the high type gets utility 1 by buying either singleton. The example is a relaxation error, not a failure of weak duality.

**Checked solutions:** [A](examples/RevenueAuctionCapstone.lean#L46), [B](examples/RevenueAuctionCapstone.lean#L52), [C](examples/RevenueAuctionCapstone.lean#L64).

## Week 9: How many menu entries

With one additive buyer and nonnegative values, a type selecting a paid entry at price $t$ must value the grand bundle at least $t$. Thus the expected payment attributable to that entry is at most the grand-bundle revenue at price $t$. Sum over the $m$ non-outside entries and take suprema: $\mathrm{REV}_{[m]}\le m\,\mathrm{BREV}$; a single bundle entry realizes the converse supremum for $m=1$. This is a corollary of Hart and Nisan (2019), Prop. 3.1, and permits arbitrary coordinate correlation. The two-axis example has types $(1,0),(0,H)$ and masses $H/(H+1),1/(H+1)$.

**Prerequisites.** Weeks 3–4, 8; `FiniteMonopolyRevenue.postedRevenue`, `FiniteMenu.utility_le_select`, `ThreeTypeRevenue.revenue_le`. [Lean sources](multi-parameter-revenue-optimal-auctions-proofs.md#week-9).

**Objectives.** Bound a measurable menu's revenue by entry count and a posted bundle benchmark under a joint law. Distinguish the outside option, a non-outside menu entry and a posted item price. Read HN-C §§3.2–3.3, Proposition 3.1(i), (iii) and inequality (6), and Example 3.2.

1. **Calculation.** For one offer priced $t$, bound its payment contribution by the grand-bundle post at $t$.
2. **Derivation.** Sum the contribution bound over a menu of at most $m$ non-outside entries. State the bound in units of the best one-entry menu's revenue, using suprema.
3. **Counterexample.** At $H=3$ in the two-axis example, certify that a two-entry menu earns more than the best bundle price. Explain why it is not a product-law example.

**Solutions.** A: outside utility zero implies each type choosing the entry has total value at least $t$, so the choice event is contained in the inclusive bundle tail. B: sum and take suprema; one bundle offer realizes each posted price, and the reverse bound holds for a menu of size one. For a deterministic menu one can further remove dominated duplicate allocations and count at most $2^k-1$ nonempty subsets. C: the two singleton offers extract $3/2$, and the best bundle price earns 1. On the positive-axis events each coordinate can be positive, but the joint strictly positive event has probability zero.

**Checked solutions:** [A](examples/RevenueAuctionApproximation.lean#L27), [B](examples/RevenueAuctionApproximation.lean#L37), [C](examples/RevenueAuctionApproximation.lean#L43).

## Week 10: Two independent goods

Hart and Nisan, Theorem 1 and §4.1, bound optimal revenue for a *single* additive buyer by twice the sum of the one-good monopoly revenues. The distributions need not be identical. For the region $X\ge Y$, hold $Y=y$ fixed. Giving the second item's value as a rebate $yq_2$ makes a truthful one-good mechanism with the same truthful utility and deviations in the first coordinate. Normalize its payment to use the one-dimensional revenue bound; $yP(X\ge y)$ is itself a posted-price revenue. This bounds the slice by twice the first item's revenue. Integrate and exchange the two roles. Under correlation the conditional distribution of $X$ at $Y=y$ can differ from its marginal; that is exactly where the argument stops. Use nonnegative positive-payment contributions for the two-region inequality. The signed optimum agrees with the extended nonnegative formulation after normalization at the zero type; no finite first moment is required.

**Prerequisites.** Weeks 3, 6, 9; `TwoGoodPrices.separate_eq_marginal_sum`, `FiniteMonopolyRevenue.exists_threshold_mixture_bound`, `MenuSizeRevenue.menuRevenue_one`. [Lean sources](multi-parameter-revenue-optimal-auctions-proofs.md#week-10).

**Objectives.** Prove the two-item inequality first as a finite-support exercise and then read its full distributional statement. Name the precise use of independence and the reason that extended revenue does not need a finite mean. Read HN-I Theorem 1, §4.1.

1. **Calculation.** Both marginals are on $\{1,2\}$, but their high probabilities are $1/2$ and $3/4$. Compute the $(2,2)$ atom, maximize separate-price revenue, and evaluate the bundle at 3.
2. **Derivation.** Derive the fixed-$y$ estimate and integrate it in both coordinate orders. State the two signed-revenue bounds with the distinct admissible report domains and the separate-price benchmark on pushforward laws in the finite version.
3. **Counterexample.** Compare $P(X=2\mid Y=2)$ with $P(X=2)$ for the fair diagonal law. Also compute the *raw* first-good sliced transfer at report 0 when pricing each good at 1 and fixing $Y=2$.

**Solutions.** A: the diagonal atom has mass $3/8$. The candidate prices 1 and 2 earn 1 and 1 for the first item, and 1 and $3/2$ for the second. Hence SREV is $5/2$ and the bundle at 3 earns $21/8>5/2$. B: maximize the first-good slice after normalizing its zero report, and add the rebate estimate from $yP(X\ge y)$. Bound both closed halves by integrating nonnegative positive-payment contributions; duplicating diagonal mass is an upper bound. Finite report spaces need an actual DSIC/IR extension preserving supported payments, not an assumption that the finite rule was already full-domain. C: the two probabilities are 1 and $1/2$; the raw transfer is $1-2=-1$. Signed expected revenue and nonnegative slice contributions are distinct objects.

**Checked solutions:** [A](examples/RevenueAuctionApproximation.lean#L65), [B](examples/RevenueAuctionApproximation.lean#L80), [C](examples/RevenueAuctionApproximation.lean#L94).

## Week 11: Benchmark classes

Standard separate sales run one scalar, DSIC, ex-post IR auction per item, using only that item's bids, and add payments. A pure grand-bundle auction runs one such auction on scalar bundle values. Neither benchmark may price an item after learning the buyer's value for another item. Fix the other buyer's type in either benchmark. You now have a scalar truthful allocation/payment rule for buyer 1; independent *buyers* preserve buyer 1's type law when doing this. Contrast a buyer whose rival's signal equals their own value: conditional and marginal probabilities can then disagree even with only one good.

**Prerequisites.** Weeks 2, 6–7; `AllocationLottery.sum_marginal_le_one`, `FiniteMonopolyRevenue.expectedPayment_le_of_postedRevenue_le`, `FiniteRevenueProgram.conditionalWeight_probability`. [Lean sources](multi-parameter-revenue-optimal-auctions-proofs.md#week-11).

**Objectives.** Restrict each benchmark auction to its scalar information. Fix a rival's report before applying scalar IC and IR; average using buyer-level independence. Bound the rival's revenue contribution by welfare under that buyer's own IR.

1. **Calculation.** For one item and one fixed rival bid, bound the first buyer's expected payment on $0,2,3$ with masses $1/4,1/4,1/2$.
2. **Derivation.** Average the fixed-rival bounds for a given item and for the grand bundle. Explain what payoff information each of the two scalar models discards.
3. **Counterexample.** Let both single-item values be 1 or 2 with equal probability, but identical. Build a DSIC/IR auction in which buyer 2 is never served or charged and buyer 1 faces a take-it-or-leave-it price equal to buyer 2's reported value. Compare against a single fixed price for buyer 1.

**Solutions.** A: fix the rival bid. Capacity and nonnegativity bound each winning chance by 1; substituting a different own report into DSIC gives scalar IC, and taking buyer 1’s part of IR gives scalar IR. The one-dimensional optimum then bounds payment by the best tail revenue: prices 0, 2 and 3 earn 0, $3/2$ and $3/2$. B: the conditional first-buyer law equals the marginal law for every positive-mass rival signal here. The item bid forgets other coordinates; the bundle bid retains only the sum. The two low types merge at bundle value 2, so values 2 and 6 each have mass $1/2$ and the better post earns 3. Average the fixed-rival bounds over the four equally likely rival types to get at most $3/2$ per item and 3 for the bundle. C: buyer 2 cannot change their own utility; buyer 1 faces an ordinary post at every fixed rival report. Under the common signal the induced prices collect $3/2$ in expectation, while the best marginal post earns 1. This refutes applying a marginal bound to correlated rivals, not the scalar IC argument itself.

**Checked solutions:** [A](examples/RevenueAuctionCapstone.lean#L120), [B](examples/RevenueAuctionCapstone.lean#L157), [C](examples/RevenueAuctionCapstone.lean#L184).

## Week 12: Implement the capstone

Offer buyer 1 opt-out and $(1/2,0;1/2),(0,1;2),(1,1;5)$. The three types' utility rows, in that order including opt-out, are $(0,1/2,-2,-3)$, $(0,-1/2,0,-3)$, and $(0,1,1,1)$. Hence payments are $1/2,2,5$ and expected revenue is $25/8$. Each marginal monopoly yields $3/2$; bundle values 2 and 6, each of mass $1/2$, yield optimum 3. In the implemented state-contingent rule, charge 1 on success and 0 on failure to get realized IR as well.

Buyer 2 independently values each item at 0 or $1/32$, each with probability $1/2$. Offer each realized leftover at $1/64$. The first buyer's options do not depend on buyer 2, and buyer 2 buys precisely the valuable available items. The second sale uses only leftovers, which proves capacity for each coin outcome. Expected leftover count is $(1/4)(3/2)+(1/4)(1)=5/8$; expected extra payment is $5/1024$. Total is $3205/1024$. For every separate or bundle benchmark buyer 1 contributes at most 3 by week 11 and buyer 2 contributes at most their expected total value, $1/32$, by IR and feasibility. The strict comparison is $3205/1024>97/32$. These bounds are not claims about unrestricted two-bidder OPT or the best deterministic auction. This is a constructed exercise, not a two-bidder theorem of Hart and Nisan.

**Prerequisites.** Weeks 4, 6, 8, 11; `FiniteMenu.select_eq_iff`, `FiniteMonopolyRevenue.exists_optimal_postedMechanism`, `ThreeTypeRevenue.optimal_revenue`, `ThreeTypeRevenue.item_first_le`. [Lean sources](multi-parameter-revenue-optimal-auctions-proofs.md#week-12).

**Objectives.** Audit labeled allocations, all utility rows and expected transfers. Construct a capacity-feasible two-buyer auction and distinguish truthfulness in expectation from realized IR.

1. **Calculation.** Expand both ordered singleton allocations and all three utility rows. Identify the two payment-sensitive tie rows and compute the lottery's expected payment.
2. **Derivation.** Compose the first choice with leftover sales. Check capacity and participation in every coin outcome, and IC in expected utility. Compute leftover count, incremental revenue and total revenue.
3. **Counterexample.** Refute “the lottery that beats both price benchmarks dominates deterministic mechanisms,” with a deterministic truthful IR witness.

**Solutions.** A: the half lottery is on the **first** item at expected price $1/2$, and the deterministic singleton is on the **second** item at 2. The second type's zero-surplus tie and the high type's three-way tie go to prices 2 and 5. B: the first buyer is unaffected by the rival's report; the second buyer chooses optimally per leftover item. A sale yields price $1/64$ with conditional probability $1/2$ per leftover item. The mean leftover count is $5/8$, so the increment is $5/1024$. C: the deterministic singleton-and-bundle menu earns $7/2>25/8>3$. The lottery's payment is charged only on success in the realized-IR implementation.

**Checked solutions:** [A](examples/RevenueAuctionCapstone.lean#L222), [B](examples/RevenueAuctionCapstone.lean#L235), [C](examples/RevenueAuctionCapstone.lean#L247).

## Week 13: Menu size and the research frontier

**Research context (2026-12-04), not a formal claim.** Revisit the existing [menu-size frontier](../../blueprint/roadmap/GameTheory/mechanism-design/menu-size-complexity-of-revenue-approximation.md). For one risk-neutral additive buyer, $n$ independent nonnegative item values and fixed $0<\varepsilon<1$, let $C(n,\varepsilon)$ be the least budget of menu entries for which the best menu revenue is at least $(1-\varepsilon)\mathrm{OPT}$ for every such product law. Use suprema, or restrict a mechanism-attainment formulation to finite positive optimum and allow an arbitrarily small further loss. Babaioff, Gonczarowski and Nisan (2021 version), Thm. 1.1, prove finiteness for each pair; Open Problem 1.6 asks whether the dependence on $n$ can be polynomial at each fixed accuracy. Their Thm. 1.3 gives a polynomial budget for approximating *separate-sale* revenue at fixed accuracy; their Thm. 1.5 gives an exponential lower bound when $\varepsilon=1/n$. Neither resolves fixed accuracy relative to unrestricted optimal revenue.

**Separate literature.** A newer result on the **approximation ratio of separate sale for two i.i.d. goods** is a different question from how many entries are needed as dimension varies ([Giannakopoulos and Hahn, arXiv v3, November 2026](https://arxiv.org/abs/2609.35711v3)).

**Checked partial case.** A prior concentrated on a finite set of $s$ types allows at most $s$ non-outside entries to match the unrestricted revenue supremum on that prior. The argument starts from a measurable DSIC/IR direct mechanism of arbitrary range, not merely a finite menu. Neither this result nor the subset count resolves the research question.

**Prerequisites.** Weeks 9–10; `MenuSizeRevenue.menuRevenue_one`, `iSup_expectedRevenue_prod_le_two_separateRevenue`. [Lean sources](multi-parameter-revenue-optimal-auctions-proofs.md#week-13).

**Objectives.** State the quantifiers of the menu-size question. Prove the finite-support partial result without assuming the input mechanism already has a finite menu. Separate feasible outcome counting from the number of item prices.

1. **Calculation.** Evaluate the best revenue attainable with one non-outside entry relative to BREV.
2. **Derivation.** Start with unrestricted measurable DSIC/IR selling, not an already finite menu. Prove that on a finite support, retaining sufficiently many offers and letting types choose again matches the unrestricted optimum at the level of suprema. Distinguish weak payment domination from equality for each input mechanism.
3. **Counterexample.** At price 1 per item and values 0 or 2, show that every subset can occur as the threshold purchase set. Count the nonempty outcomes; explain why a bound depending on support size cannot settle the fixed-accuracy question.

**Solutions.** A: both suprema equal BREV. B: carry over nonnegative-price offers used by supported types and keep opt-out. An IC type whose old offer survived still has its old utility maximum available, and choosing again with seller-favored ties cannot reduce its payment. If its old payment was negative, the new menu's nonnegative payments suffice. Conversely, interpreting any such menu as a direct mechanism preserves admissibility. Take suprema; no independence is needed. C: the type with value 2 precisely on $S$ buys exactly $S$, giving $2^n-1$ paid outcomes. A bound in support size does not provide a uniform bound over all product laws.

**Checked solutions:** [A](examples/RevenueAuctionApproximation.lean#L106), [B](examples/RevenueAuctionApproximation.lean#L111), [C](examples/RevenueAuctionApproximation.lean#L118).

## Week 14: Replication

Starting from production imports alone, reproduce the two benchmark optima, the lottery's payment and the dual optimum. Then add the second buyer and prove strict separation from both whole benchmark classes. Change the tie convention and identify which equal-utility rows invalidate the first calculation. A successful project distinguishes numerical evaluation, a lower bound from a feasible menu, and certified optimality.

**Prerequisites.** Weeks 1–13; `ThreeTypeRevenue.optimal_revenue`, `ThreeTypeRevenue.physical_dsic`, `ThreeTypeRevenue.physical_revenue`. [Lean sources](multi-parameter-revenue-optimal-auctions-proofs.md#week-14).

**Objectives.** Reproduce the distinct meanings of feasible revenue, optimal revenue, and whole-class separation. Change the law or the tie convention, and audit what that invalidates.

1. **Calculation.** Recover both one-buyer benchmark optima of 3. Put all mass on the high type instead and replay the bundle price 6; check its payment at equality.
2. **Derivation.** Starting with arbitrary scalar benchmark auctions, apply the class-wide ceiling and compare it to the realized two-buyer construction. State which result gives the exact one-buyer optimum rather than a lower bound.
3. **Counterexample.** Favor *lower* payment among utility maximizers. Find the changed rows, verify the new one-buyer rule is still truthful and IR, and calculate its revenue.

**Solutions.** A: the original item bounds are $3/2$ each, and prices 2 and 6 for the bundle give 2 and 3. Under the high-only change, the post at 6 pays 6. B: take the supremum over each two-buyer benchmark class: both are at most $97/32$, whereas the physical rule earns $3205/1024$. The gap above the common ceiling is exactly $101/1024$, hence the advantage over either class is at least that large. The one-buyer certificate in week 8, not the lottery, certifies $7/2$. C: the second type now opts out and the high type takes the half-first lottery. The expected payment becomes $(1/4+1/2)/2=3/8$. Utility-maximizing choice is preserved, but revenue is not.

**Checked solutions:** [A](examples/RevenueAuctionCapstone.lean#L254), [B](examples/RevenueAuctionCapstone.lean#L261), [C](examples/RevenueAuctionCapstone.lean#L276).

## Primary readings

- **HN-I.** Sergiu Hart and Noam Nisan, [*Approximate Revenue Maximization with Multiple Items*](https://arxiv.org/abs/1204.1846v2), arXiv v2, §§1, 2 and 4.1, Theorem 1, and p. 10 n. 17 (separate revenue depends only on the marginals).
- **HN-C.** Sergiu Hart and Noam Nisan, [*Selling Multiple Correlated Goods: Revenue Maximization and Menu-Size Complexity*](https://doi.org/10.1016/j.jet.2019.07.006), *Journal of Economic Theory* 183 (2019), §§3.1–3.3, Prop. 3.1 and Ex. 3.2; §4 Theorem A (context only). The correlated counterexamples do not transfer to product distributions.
- **ABHM.** Itai Ashlagi, Mark Braverman, Avinatan Hassidim and Dov Monderer, [*Monotonicity and Implementability*](https://web.stanford.edu/~iashlagi/papers/mon-rev6.pdf), *Econometrica* 78(5) (2010), §2, Theorem 1; §3, Theorem 4 (utility potential).
- **Nisan.** Noam Nisan, *Introduction to Mechanism Design (for Computer Scientists)*, in *Algorithmic Game Theory* (Cambridge, 2007), §§9.4–9.5, especially Prop. 9.27 and Def. 9.28.
- **CDW.** Yang Cai, Nikhil Devanur and S. Matthew Weinberg, [*A Duality-Based Unified Approach to Bayesian Mechanism Design*](https://arxiv.org/abs/1812.01577v1), §3, Figs. 1–2.
- **BGN.** Moshe Babaioff, Yannai A. Gonczarowski and Noam Nisan, [*The Menu-Size Complexity of Revenue Approximation*](https://arxiv.org/abs/1604.06580v4), v4, Theorems 1.1, 1.3, 1.5 and Open Problem 1.6 (context only).
