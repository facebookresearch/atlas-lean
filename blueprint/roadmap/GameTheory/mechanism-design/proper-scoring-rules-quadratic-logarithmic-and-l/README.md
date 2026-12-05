# Proper scoring rules: quadratic, logarithmic and linear rules

- [Scoring Rule](scoring-rule.md)
- [Expected Score](expected-score.md)
- [Is Proper](is-proper.md)
- [Is Strictly Proper](is-strictly-proper.md)
- [Quadratic Rule](quadratic-rule.md)
- [Quadratic Rule is Strictly Proper](quadratic-rule-is-strictly-proper.md)
- [Log Score disjunction](log-score-disjunction.md)
- [Log Score lt of full Support](log-score-lt-of-full-support.md)
- [Log Rule](log-rule.md)
- [Log Rule not Strictly Proper](log-rule-not-strictly-proper.md)
- [Linear Rule](linear-rule.md)
- [Linear Rule not Proper](linear-rule-not-proper.md)

## A semester on scoring rules, peer prediction and prediction markets

Fourteen weekly lessons ask one question four ways: when is a reported probability the reporter's real belief, and what exactly does each guarantee say? The answers differ. A proper scoring rule makes truthful reporting a maximizer of the expected score, computed before the outcome is observed, for one forecaster and one belief; a strictly proper rule makes it the only maximizer. Peer prediction has no outcome to observe; it scores reports against other reports. In the mechanisms studied here, truth-telling is a best response to truthful peers under stated assumptions, and other equilibria can coexist. A market maker builds prices from a scoring rule; prices that are positive and sum to one are a construction, not evidence that anyone forecast well. Calibration compares forecasts with realized frequencies; it is a property of data, which none of the incentive results promises.

Every week states its objectives, the pages it builds on, and its reading; develops the mathematics; and ends with three graded exercises (compute an instance, derive the identity, test a stronger claim) followed by worked solutions. The notation is fixed for the whole course: $X$ is a finite set of outcomes, $p$ is the belief, $q$ is the report, and $i$ is the outcome that occurs. Some sources swap the letters $p$ and $q$; the lessons say so where it matters.

Before starting you need finite probability with conditional probability and Bayes' rule, convex functions on a simplex, and the natural logarithm. [Gibbs' inequality](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy-le-cross-entropy.md) and [its equality case](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/cross-entropy-eq-shannon-entropy-iff.md) are used from Week 5 on.

- [Week 1: Beliefs, reports and outcomes](#week-1-beliefs-reports-and-outcomes)
- [Week 2: Proper and strictly proper rules, rewards and losses](#week-2-proper-and-strictly-proper-rules-rewards-and-losses)
- [Week 3: The quadratic rule and the Brier score](#week-3-the-quadratic-rule-and-the-brier-score)
- [Week 4: Supporting planes and the Savage representation](../proper-scoring-rules/README.md#week-4-supporting-planes-and-the-savage-representation)
- [Week 5: The logarithmic rule and its boundary](../proper-scoring-rules/README.md#week-5-the-logarithmic-rule-and-its-boundary)
- [Week 6: Common-prior peer beliefs](../reputation-and-peer-to-peer-incentives/README.md#week-6-common-prior-peer-beliefs)
- [Week 7: Truthful equilibrium in peer prediction](../reputation-and-peer-to-peer-incentives/README.md#week-7-truthful-equilibrium-in-peer-prediction)
- [Week 8: Uninformative equilibria](../reputation-and-peer-to-peer-incentives/README.md#week-8-uninformative-equilibria)
- [Week 9: The Bayesian truth serum and its payment](../reputation-and-peer-to-peer-incentives/README.md#week-9-the-bayesian-truth-serum-and-its-payment)
- [Week 10: Why truth-telling is an equilibrium of the truth serum](../reputation-and-peer-to-peer-incentives/README.md#week-10-why-truth-telling-is-an-equilibrium-of-the-truth-serum)
- [Week 11: Market scoring rules](../standard-scoring-rules/README.md#week-11-market-scoring-rules)
- [Week 12: LMSR construction and prices](../standard-scoring-rules/logarithmic-market-scoring-rule-lmsr-cost-functi/README.md#week-12-lmsr-construction-and-prices)
- [Week 13: Gauge shifts and the market maker's risk](../standard-scoring-rules/logarithmic-market-scoring-rule-lmsr-cost-functi/README.md#week-13-gauge-shifts-and-the-market-makers-risk)
- [Week 14: Capstone: three kinds of truthfulness](../standard-scoring-rules/README.md#week-14-capstone-three-kinds-of-truthfulness)
- [Frontier, as of 4 December 2026: learning agents in peer prediction](../standard-scoring-rules/README.md#frontier-as-of-4-december-2026-learning-agents-in-peer-prediction)

The main readings are cited by short names. GR: T. Gneiting and A. E. Raftery, [Strictly Proper Scoring Rules, Prediction, and Estimation](https://doi.org/10.1198/016214506000001437), Journal of the American Statistical Association 102 (2007), 359–378. W: B. Waggoner, [Proper Scoring Rules and Prediction Markets](https://www.cis.upenn.edu/~aaroth/courses/slides/agt17/lect23.pdf), NETS 412 Lecture 23, University of Pennsylvania, 20 April 2017. MRZ: N. Miller, P. Resnick and R. Zeckhauser, [Eliciting Informative Feedback: The Peer-Prediction Method](https://doi.org/10.1287/mnsc.1050.0379), Management Science 51(9) (2005), 1359–1373. P: D. Prelec, [A Bayesian Truth Serum for Subjective Data](https://doi.org/10.1126/science.1102081), Science 306 (2004), 462–466. H: R. Hanson, [Logarithmic Market Scoring Rules for Modular Combinatorial Information Aggregation](https://www.ubplj.org/index.php/jpm/article/view/417), Journal of Prediction Markets 1(1) (2007), 3–15, doi:10.5750/jpm.v1i1.417; the author's [January 2002 preprint](https://mason.gmu.edu/~rhanson/mktscore.pdf) has the same sections. F: S. Feng, F.-Y. Yu and Y. Chen, [Peer Prediction for Learning Agents](https://arxiv.org/abs/2208.04433v4), arXiv:2208.04433v4 (14 November 2026).

## Week 1: Beliefs, reports and outcomes

Objectives. Keep three objects apart: the belief $p$, the report $q$ and the outcome $i$. Decide whether a weight vector is a probability distribution. Compute an expected score, recognize the realized score as the expectation under a point mass, and use the fact that an expected score is affine in the belief.

Prerequisites. [The probability simplex](../../noncooperative-games/no-regret-dynamics/external-and-swap-regret/is-simplex.md) and [its coordinate description](../../noncooperative-games/no-regret-dynamics/external-and-swap-regret/is-simplex-iff.md); [scoring rules](scoring-rule.md) and [expected scores](expected-score.md). Reading: W §1.

A distribution on $X$ is a vector $p$ with $p_j \ge 0$ for every $j$ and $\sum_j p_j = 1$; both clauses are needed. A scoring rule assigns a real score $S(q,i)$ to a report $q$ and an outcome $i$. The forecaster who believes $p$ and reports $q$ expects

$$\mathbb{E}_p S(q) = \sum_{i \in X} p_i \, S(q,i).$$

The rule is evaluated at the report, while the weights come from the belief; swapping the two roles changes the question. The weighted sum is defined for any weight vector, but it is an expectation only when the weights form a distribution. For the point mass $\delta_i$ on outcome $i$ the expectation is the realized score, $\mathbb{E}_{\delta_i} S(q) = S(q,i)$. For two beliefs $p, p'$ and $0 \le \lambda \le 1$,

$$\mathbb{E}_{\lambda p + (1-\lambda) p'} S(q) = \lambda \, \mathbb{E}_p S(q) + (1-\lambda) \, \mathbb{E}_{p'} S(q),$$

because each term of the sum is linear in the weights. Week 4 builds the Savage representation from this one line.

### Week 1 exercises

Exercise 1.1 (compute). On three outcomes, a report $q$ earns the rewards $S(q,1), S(q,2), S(q,3) = 2, -1, 4$. Compute the expected score under the belief $p = (1/2, 1/3, 1/6)$.

Exercise 1.2 (derive). Prove the point-mass and mixture identities above. Use them to compute the expected score of the same report under $p = \tfrac12 \delta_1 + \tfrac12 (0, \tfrac12, \tfrac12)$ without writing $p$ out.

Exercise 1.3 (test a stronger claim). Claim: any weights that sum to one give an expected score. Test it on two outcomes with the weights $(-1, 2)$.

### Week 1 solutions

Solution 1.1. The weights $1/2, 1/3, 1/6$ are nonnegative and sum to $1$, so $p$ is a distribution, and $\mathbb{E}_p S(q) = \tfrac12 \cdot 2 + \tfrac13 \cdot (-1) + \tfrac16 \cdot 4 = 1 - \tfrac13 + \tfrac23 = \tfrac43$.

Solution 1.2. Under $\delta_i$ every weight but the $i$-th is zero and that one is $1$, so the sum is $S(q,i)$. For the mixture, $\sum_j (\lambda p_j + (1-\lambda)p'_j) S(q,j) = \lambda \sum_j p_j S(q,j) + (1-\lambda) \sum_j p'_j S(q,j)$. Here $\mathbb{E}_{\delta_1} S(q) = 2$ and $\mathbb{E}_{(0,1/2,1/2)} S(q) = \tfrac12(-1) + \tfrac12 \cdot 4 = \tfrac32$, so the mixture gives $\tfrac12 \cdot 2 + \tfrac12 \cdot \tfrac32 = \tfrac74$. Directly: $p = (1/2, 1/4, 1/4)$ and $1 - \tfrac14 + 1 = \tfrac74$.

Solution 1.3. The claim is false. The weights $(-1,2)$ sum to $1$, but $-1 < 0$, so they are not a distribution. With rewards $S(q,1) = 0$ and $S(q,2) = 1$ the weighted sum is $-1 \cdot 0 + 2 \cdot 1 = 2$, larger than every reward the report can earn; no expectation lies outside the range of the rewards. Normalizing the sum to one does not make a vector a distribution.

## Week 2: Proper and strictly proper rules, rewards and losses

Objectives. State [propriety](is-proper.md) and [strict propriety](is-strictly-proper.md) with their quantifiers over the simplex. Convert between rewards and losses. Prove which affine changes of a rule preserve each property, and refute strictness from mere propriety.

Prerequisites. Week 1; [the linear rule](linear-rule.md) and [its failure](linear-rule-not-proper.md). Reading: W Definition 1 and §1.1; GR §2 (scores as rewards, positively oriented).

A rule is proper if $\mathbb{E}_p S(q) \le \mathbb{E}_p S(p)$ for every pair of distributions $p, q$; it is strictly proper if, in addition, equality forces $q = p$. A loss is a negative reward: with $L = -S$, minimizing expected loss is maximizing expected score, and every statement below transfers by changing the direction of the inequalities.

Affine bridge. Let $a$ be a real number and $b$ a vector indexed by outcomes, and put $S'(q,i) = a\,S(q,i) + b_i$. For every distribution $p$,

$$\mathbb{E}_p S'(q) = a\,\mathbb{E}_p S(q) + \sum_i p_i b_i ,$$

and the last term does not depend on the report. So for $a > 0$ the expected scores of any two reports under the same belief are ordered the same way under $S$ and $S'$: $S'$ is proper if and only if $S$ is, and strictly proper if and only if $S$ is. Outcome-only offsets $b_i$ are allowed; offsets that depend on the report are not. For $a = 0$ the rule $S'(q,i) = b_i$ ignores the report: it is proper, since every report ties, and it is not strictly proper as soon as $X$ has two outcomes, since two different distributions then exist and tie.

The constant rule is the shortest proof that propriety does not imply strict propriety. The linear rule $S(q,i) = q_i$ is not even proper: $\mathbb{E}_p S(q) = \sum_i p_i q_i$ is at most $\max_j p_j$, with equality exactly for the reports supported on the most likely outcomes of $p$, those with $q_i = 0$ whenever $p_i < \max_j p_j$. The belief itself is among them exactly when its positive coordinates are all equal, as for the uniform belief, where every report earns the same, or a point mass; otherwise, as for $p = (3/4, 1/4)$ in Exercise 2.1, it is not.

Lean declarations. In `MathlibExt.GameTheory.ProperScoring`: [`expectedScore_affine`](https://github.com/facebookresearch/atlas-lean/blob/00e11e5d6aea348f2f27338ab5ca0eae5145a32d/MathlibExt/GameTheory/BrierLoss.lean#L35), [`IsProper.affine`](https://github.com/facebookresearch/atlas-lean/blob/00e11e5d6aea348f2f27338ab5ca0eae5145a32d/MathlibExt/GameTheory/BrierLoss.lean#L44) and [`IsStrictlyProper.affine`](https://github.com/facebookresearch/atlas-lean/blob/00e11e5d6aea348f2f27338ab5ca0eae5145a32d/MathlibExt/GameTheory/BrierLoss.lean#L52) (the affine bridge, with a positive factor and outcome-only offsets).

### Week 2 exercises

Exercise 2.1 (compute). For the linear rule and $p = (3/4, 1/4)$, compute the expected scores of the truthful report and of the point mass $(1, 0)$.

Exercise 2.2 (derive). Prove the affine bridge, including the strict case.

Exercise 2.3 (test a stronger claim). Claim: for every $a \ge 0$ and every strictly proper $S$, the rule $a\,S + b$ is strictly proper. Test it.

### Week 2 solutions

Solution 2.1. Truthful: $\tfrac34 \cdot \tfrac34 + \tfrac14 \cdot \tfrac14 = \tfrac{9}{16} + \tfrac{1}{16} = \tfrac58$. Point mass: $\tfrac34 \cdot 1 + \tfrac14 \cdot 0 = \tfrac34 > \tfrac58$. This is the witness of [the linear rule's failure](linear-rule-not-proper.md).

Solution 2.2. Fix distributions $p, q$. Subtracting the displayed identity at $q$ from the same identity at $p$, the offset term cancels: $\mathbb{E}_p S'(p) - \mathbb{E}_p S'(q) = a\,(\mathbb{E}_p S(p) - \mathbb{E}_p S(q))$. For $a > 0$ the left side is nonnegative exactly when the right side is, which is propriety in both directions, and it is zero exactly when the right side is zero, so the equality case $q = p$ transfers too. The proof uses $\sum_i p_i = 1$ nowhere; it uses that the offset term is the same for both reports.

Solution 2.3. False at $a = 0$. Take two outcomes, the strictly proper [quadratic rule](quadratic-rule.md) and $b = (0,0)$. Then $S' = 0$, and $p = (1/2,1/2)$ and $q = (1,0)$ tie, although $q \ne p$. The claim holds for every $a > 0$ by Exercise 2.2.

## Week 3: The quadratic rule and the Brier score

Objectives. Relate the quadratic rule used here, $Q(q,i) = q_i - \tfrac12 \sum_j q_j^2$, to the lecture's quadratic score and to the Brier score. Derive the expected regret of a misreport. Work the binary loss through on $[0,1]$, endpoints included, and show that reversing the sign destroys propriety.

Prerequisites. Week 2; [the quadratic rule](quadratic-rule.md) and [its strict propriety](quadratic-rule-is-strictly-proper.md); [the Brier score](../standard-scoring-rules/the-quadratic-brier-scoring-rule-is-strictly-proper.md), which writes the report as $p$ and the belief as $q$. Reading: GR §3.1 Example 1; W §1.1; G. W. Brier, Verification of Forecasts Expressed in Terms of Probability, Monthly Weather Review 78 (1950).

The lecture's quadratic score is $2q_i - \sum_j q_j^2 = 2\,Q(q,i)$, twice the rule here. The negative multicategory Brier score expands to

$$-\sum_j \left(q_j - \mathbf{1}[j = i]\right)^2 = -\sum_j q_j^2 + 2 q_i - 1 = 2\,Q(q,i) - 1,$$

so by the affine bridge all three rank reports identically. Under a distribution $p$, since $\sum_i p_i = 1$,

$$\mathbb{E}_p Q(q) = \sum_i p_i q_i - \tfrac12 \sum_j q_j^2, \qquad \mathbb{E}_p Q(p) - \mathbb{E}_p Q(q) = \tfrac12 \sum_j (p_j - q_j)^2 .$$

For the unhalved score, and equally for the Brier loss $\sum_j (q_j - \mathbf{1}[j=i])^2$, the expected regret of reporting $q$ is the full squared distance $\sum_j (p_j - q_j)^2$. The regret is zero only at $q = p$, which is strict propriety.

Binary forecasts are often scored with one indicator: $q$ is the forecast probability of outcome $1$, $y \in \{0,1\}$ the outcome and $\ell(q,y) = (y - q)^2$. The two-coordinate Brier loss of the forecast $(q, 1-q)$ is $(q - y)^2 + ((1-q) - (1-y))^2 = 2(y-q)^2$: the one-indicator loss counts only one of two equal squared terms. If $y = 1$ with probability $p$, then for all $p, q \in [0,1]$

$$\mathbb{E}\,\ell(q, y) = p(1-q)^2 + (1-p)q^2 = p - 2pq + q^2 = p(1-p) + (q - p)^2 .$$

The first term is the loss of the truthful forecast and the second is the regret.

Lean declarations. In `MathlibExt.GameTheory.ProperScoring`: [`brierLoss`](https://github.com/facebookresearch/atlas-lean/blob/00e11e5d6aea348f2f27338ab5ca0eae5145a32d/MathlibExt/GameTheory/BrierLoss.lean#L62), [`neg_brierLoss_eq`](https://github.com/facebookresearch/atlas-lean/blob/00e11e5d6aea348f2f27338ab5ca0eae5145a32d/MathlibExt/GameTheory/BrierLoss.lean#L67) (negative Brier is $2Q - 1$), [`isStrictlyProper_neg_brierLoss`](https://github.com/facebookresearch/atlas-lean/blob/00e11e5d6aea348f2f27338ab5ca0eae5145a32d/MathlibExt/GameTheory/BrierLoss.lean#L85), [`brierLoss_regret`](https://github.com/facebookresearch/atlas-lean/blob/00e11e5d6aea348f2f27338ab5ca0eae5145a32d/MathlibExt/GameTheory/BrierLoss.lean#L91) (the squared-distance regret), [`brierLoss_binary`](https://github.com/facebookresearch/atlas-lean/blob/00e11e5d6aea348f2f27338ab5ca0eae5145a32d/MathlibExt/GameTheory/BrierLoss.lean#L80) (the factor of two) and [`integral_bernoulli_squared_error`](https://github.com/facebookresearch/atlas-lean/blob/00e11e5d6aea348f2f27338ab5ca0eae5145a32d/MathlibExt/GameTheory/BrierLoss.lean#L110) (the binary identity, endpoints included).

### Week 3 exercises

Exercise 3.1 (compute). For $q = (1/2, 1/3, 1/6)$ and outcome $1$, compute the Brier loss and $Q(q,1)$, and check that the negative Brier score is $2Q(q,1) - 1$. Then, for $p = 3/4$, compute the expected binary loss of the truthful forecast and of $q = 1/2$, and the loss of $q = 1$ when $p = 0$.

Exercise 3.2 (derive). Derive the expected regret $\tfrac12 \sum_j (p_j - q_j)^2$ for $Q$ and the binary identity $p(1-p) + (q-p)^2$.

Exercise 3.3 (test a stronger claim). Claim: if $S$ is strictly proper, so is $-S$, since the sign is a matter of reward versus loss. Test it on $Q$ with two outcomes. Then decide whether the one-indicator loss and the two-coordinate Brier loss have the same regret.

### Week 3 solutions

Solution 3.1. $\sum_j q_j^2 = \tfrac14 + \tfrac19 + \tfrac1{36} = \tfrac{14}{36} = \tfrac7{18}$. The Brier loss at outcome $1$ is $(\tfrac12 - 1)^2 + \tfrac19 + \tfrac1{36} = \tfrac{9 + 4 + 1}{36} = \tfrac7{18}$, and $Q(q,1) = \tfrac12 - \tfrac12 \cdot \tfrac7{18} = \tfrac{11}{36}$; indeed $2 \cdot \tfrac{11}{36} - 1 = -\tfrac7{18}$. For $p = 3/4$: truthful $\tfrac34 \cdot \tfrac14 = \tfrac3{16}$; at $q = 1/2$, $\tfrac3{16} + \tfrac1{16} = \tfrac14$, a regret of $\tfrac1{16}$. At the endpoints $p = 0$, $q = 1$: $0 + (1 - 0)^2 = 1$, the loss of forecasting certainty for an event that never happens.

Solution 3.2. Using $\sum_i p_i = 1$, $\mathbb{E}_p Q(q) = \sum_i p_i q_i - \tfrac12 \|q\|^2$. Hence $\mathbb{E}_p Q(p) - \mathbb{E}_p Q(q) = \tfrac12\|p\|^2 - p \cdot q + \tfrac12 \|q\|^2 = \tfrac12 \|p - q\|^2$. For the binary loss, $p(1-q)^2 + (1-p)q^2 = p - 2pq + pq^2 + q^2 - pq^2 = p - 2pq + q^2$, and $p(1-p) + (q-p)^2 = p - p^2 + q^2 - 2pq + p^2$ is the same polynomial. No step divides or takes a logarithm, so the identity holds at $p, q \in \{0, 1\}$ too.

Solution 3.3. False. For $-Q$ and $p = (1/2,1/2)$: truthful $-(\tfrac12 - \tfrac14) = -\tfrac14$; the point mass $(1,0)$ scores $-(\tfrac12 - \tfrac12) = 0 > -\tfrac14$. Reversing the sign of a reward makes it a loss to be minimized, and maximizing it as a reward then rewards distance from the belief. The two binary losses have the same minimizer but not the same regret: the two-coordinate loss doubles it, $2(q-p)^2$, so for $p = 3/4$, $q = 1/2$ the regrets are $\tfrac1{16}$ and $\tfrac18$.
