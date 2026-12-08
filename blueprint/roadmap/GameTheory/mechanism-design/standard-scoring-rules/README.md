# Standard scoring rules

Strictly proper scoring rules for finite outcomes, the quadratic (Brier) and spherical rules, and the logarithmic market scoring rule (LMSR), a cost-function market maker whose prices sum to one and whose worst-case loss, for positive liquidity $b$ and $n$ outcomes, is at most $b \log n$.

- [The quadratic (Brier) scoring rule is strictly proper](the-quadratic-brier-scoring-rule-is-strictly-proper.md)
- [The spherical scoring rule is strictly proper](the-spherical-scoring-rule-is-strictly-proper.md)
- [Logarithmic market scoring rule (LMSR) cost-function market maker](logarithmic-market-scoring-rule-lmsr-cost-functi/README.md)
- [Lmsr Cost add const](lmsr-cost-add-const.md)
- [Lmsr Price add const](lmsr-price-add-const.md)
- [Lmsr Loss add const](lmsr-loss-add-const.md)
- [Lmsr Price zero](lmsr-price-zero.md)
- [Lmsr Price mul log](lmsr-price-mul-log.md)
- [Lmsr Price eq lmsr Price iff](lmsr-price-eq-lmsr-price-iff.md)
- [Cost from the log-score claim relation](cost-sub-eq-of-log-score-claim.md)
- [The LMSR is the unique normalized log market scoring rule](log-score-claim-iff.md)
- [Path independence](sum-range-trade-profit.md)
- [One-shot strict best response in the LMSR](expected-trade-profit-lt.md)
- [Lmsr Loss lt](lmsr-loss-lt.md)
- [The worst-case loss bound is sharp as a supremum](is-lub-range-lmsr-loss.md)
- [Increment](increment.md)
- [Telescoping of market scoring rule payments](sum-range-increment.md)
- [Expected increment](expected-increment.md)
- [One-shot strict best response in a market scoring rule](expected-increment-lt-of-is-strictly-pro.md)
- [Totalized real comparison for the log market scoring rule](expected-increment-log-rule-lt.md)
- [One-shot strict best response for the logarithmic market scoring rule](expected-log-ratio-lt.md)
- [Expected Score affine](expected-score-affine.md)
- [Affine](affine.md)
- [Affine](affine-2.md)
- [Brier Loss](brier-loss.md)
- [Neg brier Loss eq](neg-brier-loss-eq.md)
- [Brier Loss binary](brier-loss-binary.md)
- [Is Strictly Proper neg brier Loss](is-strictly-proper-neg-brier-loss.md)
- [Brier Loss regret](brier-loss-regret.md)
- [Integral bernoulli squared error](integral-bernoulli-squared-error.md)

## Weeks 11 and 14 of the course

Week 11 of the [semester on scoring rules, peer prediction and prediction markets](../proper-scoring-rules-quadratic-logarithmic-and-l/README.md#a-semester-on-scoring-rules-peer-prediction-and-prediction-markets) turns a scoring rule into a market; Weeks 12 and 13 build the logarithmic market maker in [its own folder](logarithmic-market-scoring-rule-lmsr-cost-functi/README.md#week-12-lmsr-construction-and-prices); Week 14 compares the three guarantees of the course, and a dated frontier section follows it. Notation as in the course: belief $p$, report $q$, outcome $i$.

## Week 11: Market scoring rules

Objectives. Define the market scoring rule, which pays each trader the improvement of the score of her forecast over the previous forecast. Prove that the payments telescope along any finite path of forecasts. Show that for a trader who trades once and maximizes expected payment, reporting her belief is optimal, uniquely for a strictly proper rule, and not trading gains nothing. Locate where the logarithmic version needs interior forecasts, and what the argument does not cover.

Prerequisites. Weeks 2, 3 and 5. Reading: H, sections Scoring Rules, Market Scoring Rules and Costs of Market Scoring Rules; W §2 and §2.1, Theorem 3 and the rain example.

Start from a reference forecast $p_0$. Traders arrive one at a time; the $t$-th announces a forecast $p_t$ and, when outcome $i$ occurs, receives $S(p_t, i) - S(p_{t-1}, i)$. For a fixed outcome and any finite path $p_0, p_1, \dots, p_T$ of forecasts with real scores,

$$\sum_{t=1}^{T} \big(S(p_t, i) - S(p_{t-1}, i)\big) = S(p_T, i) - S(p_0, i).$$

The sum is empty for $T = 0$, and so is the difference; a repeated forecast contributes $0$; and the proof, induction on $T$ with one cancelling pair per step, never uses which forecasts were chosen. The sponsor's total payment depends only on the first and last forecasts.

A trader with belief $p$ who meets the forecast $p_{t-1}$ and trades once expects $\mathbb{E}_p S(q) - \mathbb{E}_p S(p_{t-1})$ from announcing $q$. The second term is fixed, so propriety makes $q = p$ optimal, uniquely for a strictly proper rule; announcing $q = p_{t-1}$, not trading, earns exactly $0$; and the gain from trading truthfully is $\mathbb{E}_p S(p) - \mathbb{E}_p S(p_{t-1}) \ge 0$. The argument is about a single myopic trader. A trader who will return can gain by misreporting now and correcting later, which W notes and this week does not analyse.

For the logarithmic rule an increment is $\log p_t(i) - \log p_{t-1}(i)$. If both forecasts give outcome $i$ probability zero, it would be $-\infty - (-\infty)$, which is not defined; the logarithmic market scoring rule is therefore run along forecasts with every coordinate positive, and the market maker of Week 12 only ever posts such forecasts.

Lean declarations. In `MathlibExt.GameTheory.MarketScoringRule`: [`increment`](https://github.com/facebookresearch/atlas-lean/blob/72fd21f0f9414b4ea104424008ff2002024f69c9/MathlibExt/GameTheory/MarketScoringRule.lean#L71), [`sum_range_increment`](https://github.com/facebookresearch/atlas-lean/blob/72fd21f0f9414b4ea104424008ff2002024f69c9/MathlibExt/GameTheory/MarketScoringRule.lean#L78) (telescoping), [`expected_increment`](https://github.com/facebookresearch/atlas-lean/blob/72fd21f0f9414b4ea104424008ff2002024f69c9/MathlibExt/GameTheory/MarketScoringRule.lean#L86), [`expectedIncrement_lt_of_isStrictlyProper`](https://github.com/facebookresearch/atlas-lean/blob/72fd21f0f9414b4ea104424008ff2002024f69c9/MathlibExt/GameTheory/MarketScoringRule.lean#L94) (the one-shot best response) and [`expectedLogRatio_lt`](https://github.com/facebookresearch/atlas-lean/blob/72fd21f0f9414b4ea104424008ff2002024f69c9/MathlibExt/GameTheory/MarketScoringRule.lean#L122) (the logarithmic version along positive forecasts).

### Week 11 exercises

Exercise 11.1 (compute). Use the binary score $S(p, y) = 2py - p^2$ of W §2.1, with $p$ the forecast probability of rain and $y = 1$ for rain. Compute both payments when a trader moves the forecast from $0.5$ to $0.6$. Then compare the path $0.5 \to 0.6 \to 0.8$ with the direct move $0.5 \to 0.8$.

Exercise 11.2 (derive). Prove the telescoping identity by induction, including $T = 0$. Show that this binary score differs from the full quadratic score of Week 3 by a factor and an outcome-only offset, and derive the optimal single trade of a trader with belief $0.7$ facing the forecast $0.5$, with its expected gain.

Exercise 11.3 (test a stronger claim). Claim A: each trader's payment depends only on the final forecast. Claim B: the logarithmic increments are always defined. Test both.

### Week 11 solutions

Solution 11.1. With rain: $S(0.6,1) - S(0.5,1) = (1.2 - 0.36) - (1 - 0.25) = 0.09$. Without rain: $-0.36 + 0.25 = -0.11$. As a trade, the trader bought $0.2$ shares that pay $1$ each if it rains, for $0.11$; W's text says she loses $0.09$ if it does not rain, but the formula gives $-0.11$, the price she paid. Along $0.5 \to 0.6 \to 0.8$ the two traders receive $0.09$ and $0.12$ if it rains, and $-0.11$ and $-0.28$ if not; the direct move pays $0.21$ and $-0.39$. The totals agree, $S(0.8, y) - S(0.5, y)$, while the allocation between traders differs.

Solution 11.2. For $T = 0$ both sides are $0$. If the identity holds for $T$, adding the term $S(p_{T+1}, i) - S(p_T, i)$ to both sides gives it for $T + 1$. The full quadratic score of the forecast $(p, 1-p)$ is $2p - 2p^2 - 1 + 2p = 2(2p - p^2) - 1$ if $y = 1$ and $1 - 2p^2 = 2(-p^2) + 1$ if $y = 0$, so it is twice the binary score plus an offset that depends only on the outcome; by the affine bridge both are strictly proper, and the offsets cancel in every increment. A trader with belief $0.7$ facing $0.5$ expects $\mathbb{E}[S(q,y)] - \mathbb{E}[S(0.5, y)] = (1.4q - q^2) - (0.7 - 0.25)$, maximized at $q = 0.7$ with gain $0.49 - 0.45 = 0.04 = (0.7 - 0.5)^2$; at $q = 0.5$ the gain is $0$.

Solution 11.3. Claim A is false: only the sum depends on the endpoints. In Solution 11.1 two payments arrive at the same final forecast $0.8$: if it rains, the trader who moves it from $0.6$ receives $0.12$, and the trader who moves it from $0.5$ receives $0.21$. Each payment depends on the forecast it replaces as well. Claim B is false: with $p_{t-1} = p_t = (1, 0)$ and outcome $2$ the increment is $-\infty - (-\infty)$. With interior forecasts every increment is finite.

## Week 14: Capstone: three kinds of truthfulness

Objectives. Reproduce one result from each part of the course and say exactly what each guarantees. Separate three properties that are often run together: a truthful report under a proper rule, a Bayesian Nash equilibrium of a specified game, and the empirical calibration of a sequence of forecasts. Show that normalized prices do not make a forecast calibrated.

Prerequisites. Weeks 3, 7, 10 and 13; [the calibration score](../../noncooperative-games/adaptive-heuristics/calibration-score.md) and [asymptotic calibration](../../noncooperative-games/adaptive-heuristics/exists-calibrated-forecast.md). Reading: W §§1–2; MRZ §2.1; D. P. Foster and R. V. Vohra, Asymptotic Calibration, Biometrika 85(2) (1998), §2.

The three guarantees answer different questions. Propriety concerns one forecaster, one belief and an outcome that will be observed: reporting the belief is a maximizer of the expected score computed before the outcome, whatever the belief is and whether or not it is accurate. A Bayesian Nash equilibrium concerns a game with a specified common prior: truthful play is a mutual best response, and other equilibria, uninformative ones included, may pay more. Calibration concerns realized data: among the rounds where the forecast was $p$, the outcome occurred with frequency close to $p$. None of the three implies another.

Lean declarations. [`MathlibExt.GameTheory.DeterministicCalibration.realCalibrationScore_threshold_lower_bound`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/DeterministicCalibration.lean#L133): against the adversary of Solution 14.3, every deterministic sequence of real forecasts over a positive horizon $t \ge 1$ has calibration score at least $1/4$, with equality exactly when every forecast is $1/2$.

### Replay the three capstone results

Use one import to check the [`brier_three_quarters`](https://github.com/facebookresearch/atlas-lean/blob/acc1d1dc2c8646aa799fdbb0c42bc04e2aeb0150/MathlibExtTest/GameTheory/InformationElicitation.lean#L68), [`binary_complete_basket`](https://github.com/facebookresearch/atlas-lean/blob/acc1d1dc2c8646aa799fdbb0c42bc04e2aeb0150/MathlibExtTest/GameTheory/InformationElicitation.lean#L78), [`irrelevant_peer_tie`](https://github.com/facebookresearch/atlas-lean/blob/acc1d1dc2c8646aa799fdbb0c42bc04e2aeb0150/MathlibExtTest/GameTheory/InformationElicitation.lean#L99) results. They use the production payment and probability definitions, not separately fitted examples.

To replay them, write a Lean file in this project whose first two lines are `import MathlibExtTest.GameTheory.InformationElicitation` and `open MathlibExtTest.GameTheory.InformationElicitation`.

Then add the lines `#check brier_three_quarters`, `#check binary_complete_basket` and `#check irrelevant_peer_tie`, one command per line, and `#print axioms fair_price_not_calibrated` to list the axioms behind the calibration example.

### Week 14 exercises

Exercise 14.1 (compute). Reproduce the three results replayed above: the regret $1/16$ of the binary forecast $1/2$ when the belief is $3/4$ (Week 3); the tie of Week 7 when signals are irrelevant, two equally likely states with likelihood $1/2$ in both, where against a truthful peer announcing $0$ and announcing $1$ earn the same under every scoring rule; and the complete basket of Week 13, for the two-outcome market maker with $b = 1$ at shares $(0, \log 3)$, before and after adding $-2$ to every share. Then, as a separate contrast that is not one of the three, compute the strict quadratic penalty for a false report in the relevant-signal fixture of Week 7.

Exercise 14.2 (derive). A forecaster believes each day's outcome is a fair coin and announces $1/2$ every day, which is also the logarithmic market maker's price at zero shares. Outcome $1$ occurs on every one of $t \ge 1$ days. Compute the calibration score, and explain why the forecast is nevertheless the truthful report and the price is a valid price.

Exercise 14.3 (test a stronger claim). Claim: a mechanism under which truthful reporting is optimal, or an equilibrium, produces calibrated forecasts. Refute it with Exercise 14.2 and with Week 8. Then say what a forecaster needs in order to be approximately calibrated against every adversary, and in what sense the asymptotic-calibration result provides it.

### Week 14 solutions

Solution 14.1. Week 3: $\tfrac34\cdot\tfrac14 + (\tfrac12 - \tfrac34)^2 - \tfrac3{16} = \tfrac1{16}$. Irrelevant signals: every pair of signals has probability $\tfrac14$, so $g(\cdot\mid 0) = g(\cdot \mid 1) = (\tfrac12, \tfrac12)$; a truthful peer's report then has the same law whatever the rater observed, and announcing $s'$ earns $\tfrac12 S((\tfrac12,\tfrac12), 0) + \tfrac12 S((\tfrac12,\tfrac12), 1)$ for either $s'$, under any rule $S$. Week 13: $e^0 + e^{\log 3} = 4$, so the prices are $(1/4, 3/4)$ and the cost is $\log 4$; adding $-2$ to every share multiplies each exponential by $e^{-2}$, which leaves the prices unchanged and changes the cost by exactly $-2$, to $\log 4 - 2$. The trade pays out $-2$ in either outcome, equal to its cost change, so its net profit is zero. The contrast: in the relevant fixture $g(\cdot \mid 1) = (5/8, 3/8)$ and $g(\cdot\mid 0) = (3/8,5/8)$, and the false report costs $\tfrac12 \cdot 2 \cdot (\tfrac14)^2 = \tfrac1{16}$ under $Q$: strict, because these signals are relevant.

Solution 14.2. For $t \ge 1$, all $t$ rounds carry the forecast $1/2$, and the outcome frequency on them is $1$, so the calibration score is $(1 - \tfrac12)^2 \cdot \tfrac tt = \tfrac14$, the largest possible for this forecast. Yet announcing $1/2$ is a maximizer of the expected score of a forecaster whose belief is $1/2$, under any proper rule, and $(1/2, 1/2)$ is the market maker's positive, normalized price at zero shares. Propriety rewards reporting the belief one has; normalization is a property of how prices are constructed; neither says anything about the outcomes that then occur.

Solution 14.3. Exercise 14.2 is a truthful report that is miscalibrated. In Week 8 the all-$1$ profile is an equilibrium whose implied forecast of a peer's report, $5/8$ for outcome $1$, is not what happens, since the peers report $1$ with certainty; equilibrium does not make the implied forecasts calibrated either. A deterministic forecaster cannot be approximately calibrated against every adversary: an adversary who knows the past, and hence the next deterministic forecast, can choose outcome $1$ whenever it is at most $1/2$ and $0$ otherwise, which keeps the calibration score at least $1/4$ at every horizon $t \ge 1$, in the sense of Exercise 14.2. Randomization is needed, and suffices in the following sense (Foster and Vohra, as the linked page states it): for each tolerance $\varepsilon > 0$ there are a grid $\{0, 1/k, \dots, 1\}$ and a randomized forecasting rule such that, against every Nature who chooses each outcome knowing the past but not the current randomization, the calibration score after $t$ rounds is below $\varepsilon$ with probability greater than $1 - \varepsilon$ for all large $t$. The grid and the rule depend on $\varepsilon$.

## Frontier, as of 4 December 2026: learning agents in peer prediction

The fixed-channel computation: [`expectedPayment_eq`](https://github.com/facebookresearch/atlas-lean/blob/fbea2f62ad31134b4b172aa81e82b8ebb4a67ef8/MathlibExt/GameTheory/CorrelatedAgreement.lean#L47) and [`expectedPayment_eq_zero_of_constant`](https://github.com/facebookresearch/atlas-lean/blob/fbea2f62ad31134b4b172aa81e82b8ebb4a67ef8/MathlibExt/GameTheory/CorrelatedAgreement.lean#L60) give the payoff factorization and the zero payoff of an uninformative channel.

This section is dated because its subject is moving; it is not part of the course's proved results. Source: F, arXiv:2208.04433v4 of 14 November 2026, §§1–4 and 6 and Appendix D. Its conference version is S. Feng, F.-Y. Yu and Y. Chen, Peer Prediction for Learning Agents, Advances in Neural Information Processing Systems 35 (2022), 17276–17286, [doi:10.52202/068431-1256](https://doi.org/10.52202/068431-1256).

Setting (F §2). Two agents, Alice and Bob, answer task $t = 1, 2, \dots$ with binary signals $(X_t, Y_t)$, independent and identically distributed across tasks with a full-support law (Assumption 2.1) that is positively correlated, $\min\{P(0,0), P(1,1)\} > \max\{P(0,1), P(1,0)\}$ (Assumption 2.2). The sequential correlated agreement (CA) mechanism of Eq. (1) pays Alice $\mathbf{1}[\hat x_t = \hat y_t] - \mathbf{1}[\hat x_t = \hat y_{t-1}]$, and Bob symmetrically, with $\hat x_0 = \hat y_0 = 0$ for the first round. Each agent has four pure strategies: truthful, flipping, always $1$, always $0$. With consistent strategies CA is strongly truthful (Dasgupta and Ghosh, WWW 2013, as F §2 reports): truthful play is a Bayesian Nash equilibrium paying strictly more than any equilibrium that is not a relabeling. In this model, without additional information about the labels, no mechanism without verification can tell truthful play from joint flipping (F §2 notes that one more bit, such as whether $0$ is a priori more likely than $1$, would separate them), so F's truthful convergence (Definition 2.3) asks that, almost surely, both agents' realized pure strategies converge to truthful, or both to flipping.

A fixed instance. Take $P(0,0) = P(1,1) = 3/8$ and $P(0,1) = P(1,0) = 1/8$. Both assumptions hold. For $t \ge 2$ the tasks $t$ and $t-1$ are independent and each marginal is uniform, so under truthful play $\Pr(X_t = Y_t) = 3/4$ and $\Pr(X_t = Y_{t-1}) = \tfrac12\cdot\tfrac12 + \tfrac12\cdot\tfrac12 = \tfrac12$: each agent expects $1/4$ per round. Joint flipping also earns $1/4$; both agents always reporting $1$ earn $1 - 1 = 0$; truthful against flipping earns $1/4 - 1/2 = -1/4$; truthful against a constant reporter earns $1/2 - 1/2 = 0$. In general, suppose Alice reports $1$ with probability $a_x$ on signal $x$ and Bob with probability $b_y$ on signal $y$, each using private randomization that is independent of the other's, given the signals, and independent across tasks, which are themselves independent. Then the per-round expected payment is $2\,(P(0,0)P(1,1) - P(0,1)P(1,0))\,(a_1 - a_0)(b_1 - b_0)$; here the determinant is $\tfrac9{64} - \tfrac1{64} = \tfrac18$, so truthful play gives $2 \cdot \tfrac18 = \tfrac14$ and any constant reporter gives $0$ (in Lean, [`MathlibExt.GameTheory.CorrelatedAgreement.expectedPayment_eq`](https://github.com/facebookresearch/atlas-lean/blob/fbea2f62ad31134b4b172aa81e82b8ebb4a67ef8/MathlibExt/GameTheory/CorrelatedAgreement.lean#L47) and [`expectedPayment_eq_zero_of_constant`](https://github.com/facebookresearch/atlas-lean/blob/fbea2f62ad31134b4b172aa81e82b8ebb4a67ef8/MathlibExt/GameTheory/CorrelatedAgreement.lean#L60)). The independence is needed: if both agents ignore their signals and copy one shared fair coin, fresh each task, each reporting channel is constant ($a_0 = a_1 = b_0 = b_1 = \tfrac12$), yet same-task agreement is $1$ and cross-task agreement $\tfrac12$, so they earn $\tfrac12$, not $0$. This fixed-channel calculation is a property of one payment rule and one law, not of any learning dynamics.

What is known about learning. No regret alone does not suffice. F §3.1 defines an agent's regret against the best of the four pure strategies in hindsight, holding the other agent's reports fixed, and calls the agents no regret when the expected regret over $T$ rounds, over signals and algorithms, is $o(T)$. For every sequential mechanism of a fixed rank $k$, whose payment in a round depends on the last $k$ rounds of reports, there are such no-regret algorithms for both agents under which truthful convergence fails (F Theorem 3.1; the agents settle on uninformative reports). F then studies reward-based algorithms, which choose option $i$ in round $t$ with probability $f_i(R_{1,t-1}, \dots, R_{4,t-1})$ for one update function $f$ fixed across rounds, applied to the cumulative payoffs the four options would have earned; $f$ is exchangeable, order-preserving and fully exploiting (Assumptions 3.3–3.5), and each round's choice uses fresh private randomness independent of the new signal pair.

The status of Theorem 4.1. The NeurIPS 2022 version of Theorem 4.1 asserts truthful convergence for every pair of such update functions. S. Alexeev ([As Stated technical note, 10 November 2026](https://as-stated.github.io/technical-notes/peer-prediction-learning-agents/v1.0.pdf); case record TA-2026-008) gives an admissible update rule, $f_i(R) \propto 1/(1 + \max_j R_j - R_i)$, under which every option keeps probability at least $1/(4(2t-1))$ in round $t$; these lower bounds are not summable, so each option, the uninformative ones included, is chosen infinitely often almost surely, and truthful convergence has probability $0$. F acknowledges the issue in v4. Its revised Theorem 4.1, in v3 of 11 November 2026 and in v4, adds a condition: for each update function $k$ there is a nonincreasing $q_k : (0,\infty) \to [0,1]$ with $\int_1^\infty q_k(x)\,dx < \infty$ and $1 - k_i(V) \le q_k(V_i - \max_{j \ne i} V_j)$ whenever that difference is positive. Without the condition, F states, the proof still gives a common truthful or flipping option whose choice probabilities tend to one almost surely. Appendix D gives the cases known to satisfy the condition: multiplicative weights (Hedge) with $q(x) = \min\{1, 3e^{-\beta x}\}$, follow the leader with uniform tie-breaking with $q = 0$, and follow the perturbed leader with $q(x) = \min\{1, 3\Pr(p_2 - p_1 \ge x)\}$, which is integrable when the noise has a finite mean, for instance bounded noise, but not for every noise distribution.

Three convergence notions must be kept apart: choice probabilities tending to one, the realized strategy being correct with probability tending to one, and the realized strategy being eventually constant, almost surely. Under the inverse-gap rule, if its choice probabilities do tend to one as F's fallback states for every admissible rule, the second notion holds while the third fails. The revised Theorem 4.1 is the authors' statement in an unrefereed revision; the counterexample above is an attributed critique of the conference statement. F §5 presents its simulations as finite-horizon illustrations, not as a verification of Theorem 4.1.

Open questions, as stated by F. F §6 states that it is open whether some mechanism for non-binary signals guarantees truthful convergence, and proposes wider families of learning algorithms, such as time-varying update functions (decreasing-$\varepsilon$ greedy is outside the family, F Remark 3.7); F §1 proposes characterizing all learning algorithms that converge to truthful reporting; and F §6 expects its techniques to extend to signals generated by a Markov chain. These are the source's open questions; the course claims nothing beyond them. Analysing one algorithm on the fixed instance above is an exercise, not a contribution to them.

Exercise 14.4 (compute). Verify the five per-round expected payments of the fixed instance. Then show that Hedge satisfies the revised condition with $q(x) = \min\{1, 3e^{-\beta x}\}$, and that the inverse-gap rule cannot: when the other three cumulative payoffs are equal and trail by $d > 0$, compute $1 - f_1$.

Solution 14.4. Same-task agreement under truthful play is $P(0,0) + P(1,1) = 3/4$, cross-task agreement is $1/2$, hence $1/4$; flipping both reports leaves both agreements unchanged; constant reports agree always, on the same task and across tasks, hence $0$; truthful against flipping agrees on the same task with probability $P(0,1) + P(1,0) = 1/4$ and across tasks with probability $1/2$; truthful against a constant agrees with probability $1/2$ in both terms. For Hedge, $1 - f_1 = \sum_{j \ne 1} e^{\beta R_j}/\sum_k e^{\beta R_k} \le 3e^{\beta(\max_{j\ne 1} R_j - R_1)}$, and $1 - f_1 \le 1$ always, so $q(x) = \min\{1, 3e^{-\beta x}\}$ works and is integrable. For the inverse-gap rule, $a_1 = 1$ and $a_j = 1/(1+d)$ for $j \ne 1$, so $1 - f_1 = \frac{3/(1+d)}{1 + 3/(1+d)} = \frac{3}{4 + d}$; any admissible $q$ must satisfy $q(d) \ge 3/(4+d)$, whose integral over $[1,\infty)$ diverges.
