# Proper scoring rules

- [Is Proper iff exists convex On subgradient](is-proper-iff-exists-convex-on-subgradie.md)
- [Is Strictly Proper iff exists strict Convex On subgradient](is-strictly-proper-iff-exists-strict-con.md)
- [Is Proper iff convex On expected Score subgradient](is-proper-iff-convex-on-expected-score-s.md)
- [Is Strictly Proper iff is Proper and strict Convex On](is-strictly-proper-iff-is-proper-and-str.md)
- [EReal Scoring Rule](ereal-scoring-rule.md)
- [Is Regular](is-regular.md)
- [Expected Score](expected-score.md)
- [Is Proper](is-proper.md)
- [Is Strictly Proper](is-strictly-proper.md)
- [Of Real](of-real.md)
- [Expected Score of Real](expected-score-of-real.md)
- [Is Regular of Real](is-regular-of-real.md)
- [Is Proper of Real iff](is-proper-of-real-iff.md)
- [Is Strictly Proper of Real iff](is-strictly-proper-of-real-iff.md)
- [Expected Score eq bot iff](expected-score-eq-bot-iff.md)
- [Expected Score ne top](expected-score-ne-top.md)
- [Exists expected Score self eq coe](exists-expected-score-self-eq-coe.md)
- [Is Proper iff exists convex On subgradient](is-proper-iff-exists-convex-on-subgradie-2.md)
- [Is Strictly Proper iff exists strict Convex On subgradient](is-strictly-proper-iff-exists-strict-con-2.md)
- [Is Proper iff convex On expected Score subgradient](is-proper-iff-convex-on-expected-score-s-2.md)
- [Is Strictly Proper iff is Proper and strict Convex On](is-strictly-proper-iff-is-proper-and-str-2.md)
- [Log Rule](log-rule.md)
- [Log Rule of eq zero](log-rule-of-eq-zero.md)
- [Log Rule of pos](log-rule-of-pos.md)
- [Is Regular log Rule](is-regular-log-rule.md)
- [Expected Score log Rule eq bot iff](expected-score-log-rule-eq-bot-iff.md)
- [Is Strictly Proper log Rule](is-strictly-proper-log-rule.md)
- [Balanced Score Prize](balanced-score-prize/README.md)

## Weeks 4 and 5 of the course

These two weeks of the [semester on scoring rules, peer prediction and prediction markets](../proper-scoring-rules-quadratic-logarithmic-and-l/README.md#a-semester-on-scoring-rules-peer-prediction-and-prediction-markets) characterize every proper rule on finitely many outcomes by a convex function, and then treat the one standard rule whose scores leave the real line. Notation as in the course: belief $p$, report $q$, outcome $i$, and $\Delta(X)$ for the distributions on $X$.

## Week 4: Supporting planes and the Savage representation

Objectives. State the Savage representation for real-valued rules and for regular rules with scores in $[-\infty,\infty)$. Rebuild the quadratic rule from its convex function through a supporting plane. Explain why a slope may be shifted along the all-ones direction, why a kink admits several slopes, and why an affine function gives a rule that is proper but not strict. Use no derivative at the boundary of the simplex.

Prerequisites. Weeks 1 to 3. The real-valued forms: [propriety](is-proper-iff-exists-convex-on-subgradie.md) and [strict propriety](is-strictly-proper-iff-exists-strict-con.md) through a convex function and a subgradient selection, and [propriety](is-proper-iff-convex-on-expected-score-s.md) and [strict propriety](is-strictly-proper-iff-is-proper-and-str.md) through the expected-score function. The extended forms: [rules with scores in the extended line](ereal-scoring-rule.md), [regularity](is-regular.md), [extended expected scores](expected-score.md), [finite self-expected scores](exists-expected-score-self-eq-coe.md), [propriety](is-proper-iff-exists-convex-on-subgradie-2.md) and [strict propriety](is-strictly-proper-iff-exists-strict-con-2.md) by subgradients. Reading: GR §3.1, inequality (9), Definition 2 and Theorem 2 with the remark after it; W §1.2, Theorem 2.

Let $G$ be a real-valued convex function on $\Delta(X)$. A vector $G'(p)$ supports $G$ at $p$ when

$$G(q) \ge G(p) + \langle G'(p), q - p \rangle \quad \text{for every } q \in \Delta(X).$$

The Savage representation says that a rule is proper exactly when, for some such $G$ and some choice of supporting vector at every point,

$$S(p, i) = G(p) - \langle G'(p), p \rangle + G'_i(p).$$

One direction is a computation: averaging over $i \sim q$ and using $\sum_i q_i = 1$ gives $\mathbb{E}_q S(p) = G(p) + \langle G'(p), q - p\rangle$, the supporting plane at $p$ evaluated at $q$, which lies below $G(q) = \mathbb{E}_q S(q)$. For the other direction put $G(q) = \mathbb{E}_q S(q)$. Propriety says $G(q) = \max_r \mathbb{E}_q S(r)$, a pointwise maximum of functions affine in $q$, hence convex; and the score vector $S(p, \cdot)$ is itself a supporting vector at $p$. The theorems above take exactly that vector, so no differentiability is assumed anywhere, at the boundary or inside. Strict propriety corresponds to strict convexity of $G$.

With scores in $[-\infty, \infty)$ the same statement holds for regular rules: no score is $+\infty$, and a score is $-\infty$ only at an outcome the report gives probability zero. The supporting vector may then have entries $-\infty$, but only where $p$ is zero, so $\langle G'(p), q-p\rangle$ never multiplies $-\infty$ by a negative number, and $G$ itself stays real: the self-expected score of a regular rule is finite. Expected scores use $0 \cdot (-\infty) = 0$.

At an interior report every component of the supporting vector is finite. Requiring finite components on the entire simplex would give only finite scores and exclude the [logarithmic score at a zero-probability outcome](log-rule-of-eq-zero.md).

### Week 4 exercises

Exercise 4.1 (compute). Let $G(q) = \sum_j q_j^2$ with supporting vector $2q$. Compute the score vector $S(p,\cdot)$ at $p = (1/2, 1/3, 1/6)$, identify the rule, and compute the gap between $G(q)$ and the supporting plane at $p$. What does $\tfrac12 G$ produce?

Exercise 4.2 (derive). Show that replacing $G'(p)$ by $G'(p) + c\,\mathbf{1}$, for any real $c$, changes neither the supporting inequality on the simplex nor the score. Then derive $\mathbb{E}_q S(p) = G(p) + \langle G'(p), q-p\rangle$.

Exercise 4.3 (test a stronger claim). Claim A: the supporting vector is unique, so $G$ determines $S$. Test it with $G(q) = \max(q_1, q_2)$ on two outcomes at $p = (1/2,1/2)$. Claim B: every proper rule comes from a strictly convex $G$. Test it with an affine $G(q) = \langle a, q\rangle + b$.

### Week 4 solutions

Solution 4.1. $\langle 2p, p\rangle = 2\sum_j p_j^2$, so $S(p,i) = \sum_j p_j^2 - 2 \sum_j p_j^2 + 2p_i = 2p_i - \sum_j p_j^2$, the lecture's quadratic score. At $p = (1/2,1/3,1/6)$, $\sum_j p_j^2 = 7/18$ and $S(p,\cdot) = (11/18, 5/18, -1/18)$. The gap is $G(q) - \sum_j p_j^2 - 2\langle p, q-p\rangle = \sum_j q_j^2 - 2\langle p, q\rangle + \sum_j p_j^2 = \sum_j (q_j - p_j)^2$, the Week 3 regret. The function $\tfrac12 G$ with supporting vector $p$ produces $p_i - \tfrac12 \sum_j p_j^2$, the rule $Q$ of Week 3.

Solution 4.2. For $q, p \in \Delta(X)$, $\langle c\mathbf 1, q - p\rangle = c(\sum_j q_j - \sum_j p_j) = 0$, so the supporting inequality is unchanged. In the score, the shift adds $-c\sum_j p_j + c = 0$. A shift along the all-ones direction, which is normal to the simplex, is therefore always invisible; for example the gradient $(\log p_j + 1)_j$ of $\sum_j p_j \log p_j$ at an interior point and the vector $(\log p_j)_j$ give the same score (Week 5). Conversely, for two real supporting vectors $v, w$ at the same $p$, put $d = v - w$; the two scores at outcome $i$ differ by $d_i - \langle d, p\rangle$, which vanishes for every $i$ exactly when $d$ is constant. So two choices give the same score exactly when they differ by an all-ones shift, and any other two choices give different scores, as at the kink of Exercise 4.3. For the expectation, $\sum_i q_i S(p,i) = (G(p) - \langle G'(p), p\rangle)\sum_i q_i + \sum_i q_i G'_i(p) = G(p) + \langle G'(p), q - p\rangle$.

Solution 4.3. Claim A is false. On two outcomes $G(q) = \max(q_1, q_2)$ is convex with $G(p) = 1/2$ at $p = (1/2, 1/2)$. The vector $(1,0)$ supports it there, since $\tfrac12 + (q_1 - \tfrac12) = q_1 \le \max(q_1,q_2)$, and so does $(0,1)$. They give the scores $(1, 0)$ and $(0, 1)$ at $p$: different rules, both proper, with the same $G$. Away from the kink this $G$ is affine on each half of the simplex, and the rule pays $1$ for the outcome the report makes more likely: proper, not strict. Claim B is false too. For an affine $G$ the vector $a$ supports $G$ everywhere and $S(p,i) = \langle a,p\rangle + b - \langle a, p\rangle + a_i = a_i + b$, which ignores the report; every report ties, so the rule is proper and, with two or more outcomes, not strict. Strict convexity is exactly what breaks the ties.

## Week 5: The logarithmic rule and its boundary

Objectives. Use the logarithmic rule with value $-\infty$ at a zero-probability outcome, and compute expected scores with the convention $0 \cdot (-\infty) = 0$. Show that the truthful advantage over a misreport is a Kullback–Leibler divergence. Show that assigning a finite real value to $\log 0$ breaks propriety.

Prerequisites. Week 4; [Gibbs' inequality](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy-le-cross-entropy.md) and [its equality case](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/cross-entropy-eq-shannon-entropy-iff.md). The rule: [definition](log-rule.md), [value at zero](log-rule-of-eq-zero.md), [value at positive probability](log-rule-of-pos.md), [regularity](is-regular-log-rule.md), [when the expected score is $-\infty$](expected-score-log-rule-eq-bot-iff.md), and [strict propriety on the whole simplex](is-strictly-proper-log-rule.md). The real-valued comparison: [the real logarithmic rule](../proper-scoring-rules-quadratic-logarithmic-and-l/log-rule.md), [its counterexample](../proper-scoring-rules-quadratic-logarithmic-and-l/log-rule-not-strictly-proper.md), [the log-score disjunction](../proper-scoring-rules-quadratic-logarithmic-and-l/log-score-disjunction.md) and [the full-support case](../proper-scoring-rules-quadratic-logarithmic-and-l/log-score-lt-of-full-support.md). Reading: GR §3.1 Example 3; W §1.1 and its footnote 2.

The rule is $S(q,i) = \log q_i$ when $q_i > 0$ and $S(q,i) = -\infty$ when $q_i = 0$. It is regular, so Week 4 applies, with $G(p) = \sum_j p_j \log p_j$ (negative entropy, with $0 \log 0 = 0$) and supporting vector $(\log p_j)_j$, whose entries are $-\infty$ exactly where $p$ is zero. Under a belief $p$, the expected score of a report $q$ is $-\infty$ exactly when some outcome has $p_i > 0$ and $q_i = 0$: the forecaster declared impossible something she thinks can happen. A zero-weight $-\infty$ is ignored. Otherwise every term is finite, and

$$\mathbb{E}_p S(p) - \mathbb{E}_p S(q) = \sum_{i : p_i > 0} p_i \log \frac{p_i}{q_i} = \mathrm{KL}(p \,\|\, q),$$

which is nonnegative and zero only at $q = p$ by Gibbs' inequality and its equality case. So the rule is strictly proper on the whole simplex, boundary included.

The value $-\infty$ is not a real payoff, and no real number can stand in for it. Mathlib's real logarithm `Real.log` takes the value $0$ at $0$, and with that totalization the rule $q \mapsto \log q_i$ is not proper.

### Week 5 exercises

Exercise 5.1 (compute). For $p = (1/2,1/2)$ and $q = (3/4,1/4)$ compute the two expected log scores and their difference. Then compute the expected score of $q = (0,1)$ under $p = (1,0)$, and of $q = (1,0)$ under $p = (1,0)$.

Exercise 5.2 (derive). Derive the KL identity above whenever $q_i > 0$ for every $i$ with $p_i > 0$, and explain each convention used. Check the Savage representation for $G(p) = \sum_j p_j \log p_j$.

Exercise 5.3 (test a stronger claim). Claim: setting $\log 0 = 0$ is a harmless convention, so the real-valued log rule is proper. Test it at $p = (1/2,1/2)$.

### Week 5 solutions

Solution 5.1. Truthful: $\log \tfrac12 = -\log 2 \approx -0.6931$. Misreport: $\tfrac12 \log\tfrac34 + \tfrac12\log\tfrac14 = \tfrac12 \log \tfrac3{16} \approx -0.8370$. Difference: $\tfrac12 \log\tfrac12 - \tfrac12 \log \tfrac34 + \tfrac12\log\tfrac12 - \tfrac12\log\tfrac14 = \tfrac12\log\tfrac23 + \tfrac12\log 2 = \tfrac12 \log\tfrac43 \approx 0.1438$, which is $\mathrm{KL}(p\,\|\,q)$. Under $p = (1,0)$ the report $(0,1)$ scores $1\cdot(-\infty) + 0 \cdot 0 = -\infty$. The report $(1,0)$ scores $1 \cdot \log 1 + 0\cdot(-\infty) = 0 + 0 = 0$: the second outcome has weight zero, so its $-\infty$ is ignored.

Solution 5.2. Outcomes with $p_i = 0$ contribute $0$ to both expectations: in the report's expectation each $-\infty$ score at such an outcome is multiplied by the weight $p_i = 0$, and $0 \cdot (-\infty) = 0$; in the truthful one, $0 \log 0 = 0$. Every remaining term has $p_i > 0$ and $q_i > 0$, so both logarithms are finite and $p_i\log p_i - p_i \log q_i = p_i \log(p_i/q_i)$. Summing gives $\mathrm{KL}(p\,\|\,q)$. For the representation, first check that $v = (\log p_j)_j$ supports $G$ at $p$. Its entries are $-\infty$ exactly where $p_j = 0$, and there $q_j - p_j = q_j \ge 0$, so every product $v_j (q_j - p_j)$ is a real number or $-\infty$, never $-\infty$ times a negative number. If $q_j > 0$ for some $j$ with $p_j = 0$, that product is $-\infty$, the right side $G(p) + \langle v, q - p\rangle$ is $-\infty$, and the supporting inequality holds trivially. Otherwise every term is finite: $\langle v, p\rangle = \sum_{j : p_j > 0} p_j \log p_j = G(p)$, the right side is $\sum_{j : q_j > 0} q_j \log p_j$, and $G(q)$ minus it is $\sum_{j : q_j > 0} q_j \log(q_j / p_j) = \mathrm{KL}(q\,\|\,p) \ge 0$ by Gibbs' inequality. In the score, the weights $p_j = 0$ again multiply the $-\infty$ entries, so $\langle v, p\rangle = G(p)$ is finite, and $S(p,i) = G(p) - G(p) + \log p_i = \log p_i$, with value $-\infty$ where $p_i = 0$, as Week 4 allows.

Solution 5.3. False. With $\log 0 = 0$, the report $q = (1,0)$ under $p = (1/2,1/2)$ scores $\tfrac12 \log 1 + \tfrac12 \log 0 = 0$, while the truthful report scores $-\log 2 < 0$. The totalized rule pays for declaring an outcome impossible, so it is not proper. In the real-valued statements, the strict gap needs a report that does not miss the support of the belief; the disjunction names exactly the excluded case.

## Sources

- Strictly Proper Scoring Rules, Prediction, and Estimation — Gneiting and Raftery, JASA 102 (2007), Section 3.1, Definition 2 and Theorem 2 (McCarthy, Savage); Theorem 1 for general sample spaces. <https://stat.uw.edu/raftery/Research/PDF/Gneiting2007jasa.pdf>

T. Roughgarden, [CS269I: Incentives in Computer Science, Lecture #17: Scoring Rules and Peer Prediction](https://timroughgarden.org/f16/l/l17.pdf), Stanford University, 28 November 2016: Definitions 1.1 and 1.2 (scoring rules and strict propriety, p. 2), and Section 1.5 with Proposition 1.5 (the logarithmic rule, pp. 4–5). T. Gneiting and A. E. Raftery, [Strictly Proper Scoring Rules, Prediction, and Estimation](https://doi.org/10.1198/016214506000001437), Journal of the American Statistical Association 102(477) (2007), 359–378: Section 2.1 (scores in the extended real line and propriety, p. 360), Section 3.1 with Definition 2 (regularity, p. 362), and Example 3 (the logarithmic score, p. 363).
