# Reputation Systems and Peer-to-Peer Incentives

- [Generosity equilibria in peer-to-peer file sharing](generosity-equilibria-in-peer-to-peer-file-sharing.md)
- [Miller–Resnick–Zeckhauser peer prediction](miller-resnick-zeckhauser-peer-prediction.md)
- [Sybilproofness of reputation mechanisms on trust graphs](sybilproofness-of-reputation-mechanisms-on-trust-graphs.md)
- [Subgame-perfect trigger strategies in the repeated prisoner’s dilemma](subgame-perfect-trigger-strategies-in-the-repeated-prisoners-dilemma.md)
- [Entry fees and pay-your-dues deter whitewashing](entry-fees-and-pay-your-dues-deter-whitewashing.md)
- [Response](response.md)
- [Is Equilibrium](is-equilibrium.md)
- [Root Gap](root-gap.md)
- [Lower](lower.md)
- [Upper](upper.md)

## Weeks 6 to 10 of the course

These five weeks of the [semester on scoring rules, peer prediction and prediction markets](../proper-scoring-rules-quadratic-logarithmic-and-l/README.md#a-semester-on-scoring-rules-peer-prediction-and-prediction-markets) remove the observed outcome. A rater is paid by comparing her report with other raters' reports, so the forecast being scored is a forecast of a peer, derived from a model that everyone knows; truthful reporting becomes an equilibrium of a game rather than a best response to nature, and the game has other equilibria. Weeks 6 to 8 follow MRZ, where the designer knows the common prior. Weeks 9 and 10 follow P, where the designer does not, and the population is infinite.

## Week 6: Common-prior peer beliefs

Objectives. Build the joint law of two raters' signals from a finite signal model. Compute marginals, the posterior over states, and the conditional law of a peer's signal, and check normalization, symmetry and Bayes' rule. State stochastic relevance, and explain why the peer must be a different rater.

Prerequisites. Weeks 1 and 2; [finite Bayesian games](../../noncooperative-games/extensive-form-repeated-and-bayesian-games/finite-bayesian-games-and-the-agent-normal-form/bayesian-game.md) and [type marginals](../../noncooperative-games/extensive-form-repeated-and-bayesian-games/finite-bayesian-games-and-the-agent-normal-form/marginal.md). Reading: MRZ §2 and §2.1, the definition of stochastic relevance and the two-type example.

The model has a finite set of states $\Theta$ with a prior $\pi(\theta) > 0$ for every state, a finite set of signals, and likelihoods $f(s \mid \theta) > 0$ for every signal and state. Given the state, raters' signals are independent draws from $f(\cdot \mid \theta)$. For two different raters,

$$P(s,t) = \sum_\theta \pi(\theta) f(s\mid\theta) f(t\mid\theta), \qquad P(s) = \sum_\theta \pi(\theta) f(s \mid \theta) > 0,$$

$$\pi(\theta \mid s) = \frac{\pi(\theta) f(s\mid\theta)}{P(s)}, \qquad g(t \mid s) = \frac{P(s,t)}{P(s)} = \sum_\theta \pi(\theta\mid s) f(t \mid \theta).$$

The peer forecast $g(\cdot \mid s)$ is computed from the model, not supplied as a free parameter: it is the rater's posterior over states pushed through the common likelihood. It sums to one, the pair law is symmetric, $P(s,t) = P(t,s)$, and so $P(s)\,g(t\mid s) = P(t)\,g(s \mid t)$. A signal is stochastically relevant when different signals give different peer forecasts: $s \ne s'$ implies $g(\cdot\mid s) \ne g(\cdot \mid s')$. Each rater $i$ is scored against a fixed reference rater $r(i) \ne i$, chosen independently of the reports. The formula for $P(s,t)$ uses two draws given the state, so it is the law of two distinct raters; a rater's own signal given itself is a point mass.

Throughout Weeks 6 to 8 the fixture is: two equally likely states $H$ and $L$, binary signals, $f(1 \mid H) = 3/4$ and $f(1 \mid L) = 1/4$.

Lean declarations. The model [`MathlibExt.GameTheory.PeerPrediction.SignalModel`](https://github.com/facebookresearch/atlas-lean/blob/f6a2d0ac56b9352d6a01b1ea128d64cc4305bc1e/MathlibExt/GameTheory/PeerPrediction/CommonPrior.lean#L76) comes with [`signalProb`](https://github.com/facebookresearch/atlas-lean/blob/f6a2d0ac56b9352d6a01b1ea128d64cc4305bc1e/MathlibExt/GameTheory/PeerPrediction/CommonPrior.lean#L95), [`pairLaw`](https://github.com/facebookresearch/atlas-lean/blob/f6a2d0ac56b9352d6a01b1ea128d64cc4305bc1e/MathlibExt/GameTheory/PeerPrediction/CommonPrior.lean#L100), [`profileLaw`](https://github.com/facebookresearch/atlas-lean/blob/f6a2d0ac56b9352d6a01b1ea128d64cc4305bc1e/MathlibExt/GameTheory/PeerPrediction/CommonPrior.lean#L105), [`statePosterior`](https://github.com/facebookresearch/atlas-lean/blob/f6a2d0ac56b9352d6a01b1ea128d64cc4305bc1e/MathlibExt/GameTheory/PeerPrediction/CommonPrior.lean#L109) and [`peerPosterior`](https://github.com/facebookresearch/atlas-lean/blob/f6a2d0ac56b9352d6a01b1ea128d64cc4305bc1e/MathlibExt/GameTheory/PeerPrediction/CommonPrior.lean#L114); [`pairLaw_comm`](https://github.com/facebookresearch/atlas-lean/blob/f6a2d0ac56b9352d6a01b1ea128d64cc4305bc1e/MathlibExt/GameTheory/PeerPrediction/CommonPrior.lean#L162), [`sum_peerPosterior`](https://github.com/facebookresearch/atlas-lean/blob/f6a2d0ac56b9352d6a01b1ea128d64cc4305bc1e/MathlibExt/GameTheory/PeerPrediction/CommonPrior.lean#L190), [`peerPosterior_eq_sum`](https://github.com/facebookresearch/atlas-lean/blob/f6a2d0ac56b9352d6a01b1ea128d64cc4305bc1e/MathlibExt/GameTheory/PeerPrediction/CommonPrior.lean#L201) and [`signalProb_mul_peerPosterior_comm`](https://github.com/facebookresearch/atlas-lean/blob/f6a2d0ac56b9352d6a01b1ea128d64cc4305bc1e/MathlibExt/GameTheory/PeerPrediction/CommonPrior.lean#L217) for the identities above; [`StochasticallyRelevant`](https://github.com/facebookresearch/atlas-lean/blob/f6a2d0ac56b9352d6a01b1ea128d64cc4305bc1e/MathlibExt/GameTheory/PeerPrediction/CommonPrior.lean#L119); and [`condLaw_eq_peerPosterior`](https://github.com/facebookresearch/atlas-lean/blob/f6a2d0ac56b9352d6a01b1ea128d64cc4305bc1e/MathlibExt/GameTheory/PeerPrediction/CommonPrior.lean#L329), which identifies the conditional law of a different rater's signal with the peer forecast.

### Week 6 exercises

Exercise 6.1 (compute). For the fixture compute the pair law, the marginals, the posterior over states after signal $1$, and $g(1 \mid 1)$, $g(1 \mid 0)$. Then repeat for MRZ's example, $\pi(H) = 0.5$, $f(h\mid H) = 0.85$, $f(h \mid L) = 0.45$: compute $\Pr(l)$, $g(h \mid l)$ and $g(h \mid h)$.

Exercise 6.2 (derive). Prove that $g(\cdot\mid s)$ is a distribution, that $g(t\mid s) = \sum_\theta \pi(\theta \mid s) f(t\mid\theta)$, and the Bayes identity $P(s) g(t\mid s) = P(t) g(s \mid t)$. Where are the positivity assumptions used?

Exercise 6.3 (test a stronger claim). Claim A: positive likelihoods make signals stochastically relevant. Test it with $f(1 \mid H) = f(1 \mid L) = 1/2$. Claim B: a rater could just as well be scored against her own report, since her forecast of "a signal" is the same. Test it.

### Week 6 solutions

Solution 6.1. $P(1,1) = \tfrac12 \cdot \tfrac9{16} + \tfrac12 \cdot \tfrac1{16} = \tfrac5{16}$, $P(0,0) = \tfrac5{16}$ by symmetry, and $P(1,0) = P(0,1) = \tfrac12\cdot\tfrac3{16} + \tfrac12\cdot\tfrac3{16} = \tfrac3{16}$. The marginals are $P(1) = P(0) = \tfrac12$. After signal $1$, $\pi(H\mid 1) = \tfrac{(1/2)(3/4)}{1/2} = \tfrac34$ and $\pi(L \mid 1) = \tfrac14$. Then $g(1 \mid 1) = \tfrac{5/16}{1/2} = \tfrac58$, also $\tfrac34\cdot\tfrac34 + \tfrac14\cdot\tfrac14 = \tfrac{10}{16}$, and $g(1\mid 0) = \tfrac{3/16}{1/2} = \tfrac38$. For MRZ's example, $\Pr(l) = 0.5(0.15) + 0.5(0.55) = 0.35$; $g(h \mid l) = (0.85 \cdot 0.15 \cdot 0.5 + 0.45 \cdot 0.55 \cdot 0.5)/0.35 = 0.1875/0.35 \approx 0.536$, which MRZ round to $0.54$; and $g(h\mid h) = (0.85^2 \cdot 0.5 + 0.45^2 \cdot 0.5)/0.65 = 0.4625/0.65 \approx 0.712$, printed as $0.71$.

Solution 6.2. $P(s) > 0$ because every term $\pi(\theta) f(s\mid\theta)$ is positive; that is where full support and positive likelihoods are used, and it makes every division legal. Summing $P(s,t)$ over $t$ and using $\sum_t f(t\mid\theta) = 1$ gives $P(s)$, so $\sum_t g(t \mid s) = 1$. Dividing $P(s,t)$ by $P(s)$ term by term gives $\sum_\theta \frac{\pi(\theta) f(s\mid\theta)}{P(s)} f(t\mid\theta) = \sum_\theta \pi(\theta\mid s) f(t\mid\theta)$. The formula for $P(s,t)$ is symmetric in $s$ and $t$, so $P(s) g(t\mid s) = P(s,t) = P(t,s) = P(t) g(s\mid t)$.

Solution 6.3. Claim A is false: with likelihood $1/2$ in both states, $P(s,t) = \tfrac14$ for all $s,t$ and $g(\cdot \mid 0) = g(\cdot \mid 1) = (1/2,1/2)$, so the signal says nothing about a peer. Claim B is false: the conditional law of the rater's own signal given $s$ is the point mass $\delta_s$, not $g(\cdot\mid s)$; scoring a report against itself pays any report its own score with certainty and elicits nothing. The reference rater must be a different rater, so that the conditional independence given the state applies.

## Week 7: Truthful equilibrium in peer prediction

Objectives. Set up the simultaneous reporting game of MRZ. Prove that, when every reference rater reports truthfully, each rater's truthful report is the unique best response at every signal, and conclude that truthful reporting is a strict Bayesian Nash equilibrium. Compute the penalty for a false report, and identify the tie that appears when signals are irrelevant.

Prerequisites. Week 6; Weeks 2, 3 and 5 for strictly proper rules; [Bayesian Nash equilibrium](../../noncooperative-games/extensive-form-repeated-and-bayesian-games/finite-bayesian-games-and-the-agent-normal-form/is-bayes-nash.md), its [ex-interim characterization](../../noncooperative-games/extensive-form-repeated-and-bayesian-games/finite-bayesian-games-and-the-agent-normal-form/is-bayes-nash-iff.md) and [ex-interim utility](../../noncooperative-games/extensive-form-repeated-and-bayesian-games/finite-bayesian-games-and-the-agent-normal-form/cond-interim.md); the statement page [Miller–Resnick–Zeckhauser peer prediction](miller-resnick-zeckhauser-peer-prediction.md). Reading: MRZ §2.1, Proposition 1 and its proof, and the log-score illustration.

A finite population of at least two raters observes signals from the Week 6 model. Raters are risk neutral, the model is public, and a report matters to a rater only through her payment. Rater $i$ announces $a_i$ and is paid

$$\tau_i(a) = S\big(g(\cdot \mid a_i),\ a_{r(i)}\big),$$

the score, under a strictly proper rule $S$, of the peer forecast that her announcement implies, evaluated at her reference rater's announcement.

Proposition (MRZ §2.1, Proposition 1). Assume signals are stochastically relevant. Then for every reference map with $r(i) \ne i$ and every strictly proper rule, truthful reporting is a strict Nash equilibrium of the simultaneous reporting game. Relevance is a hypothesis, not a consequence of the model: positive likelihoods allow two signals with the same likelihood row across states, and then those signals give the same peer forecast (Exercise 7.3). The proof below also needs strict propriety. For a rule known only to be proper, the same argument shows that truthful reporting is an equilibrium but gives no strictness, and a proper rule need not make the incentives strict: under the constant rule every announcement earns the same.

Proof. Fix rater $i$ with signal $s$ and suppose rater $r(i)$ reports truthfully. Because $r(i) \ne i$ and $r$ does not depend on reports, the conditional law of $a_{r(i)}$ given $S_i = s$ is the conditional law of $r(i)$'s signal, which by Week 6 is $g(\cdot \mid s)$. Announcing $s'$ therefore earns, in expectation,

$$\mathbb{E}_{t \sim g(\cdot \mid s)} S\big(g(\cdot\mid s'), t\big).$$

This is the expected score of reporting the distribution $g(\cdot \mid s')$ under the belief $g(\cdot \mid s)$. Strict propriety makes it smaller than the truthful value unless $g(\cdot \mid s') = g(\cdot \mid s)$, and stochastic relevance makes that equality fail for $s' \ne s$. So each false announcement loses strictly, at every signal of every rater. The game is a finite Bayesian game whose types are signals, with common prior the joint law of signals and positive type marginals; no type of any rater gains by a unilateral deviation to any announcement, which is the ex-interim form of Bayesian Nash equilibrium. With the logarithmic rule the peer forecasts have full support under positive likelihoods, so every score is finite. Budget balance and effort, which MRZ treat in §§2.2–2.3, are not part of this claim.

Lean declarations. In [`MathlibExt.GameTheory.PeerPrediction.SignalModel`](https://github.com/facebookresearch/atlas-lean/blob/f6a2d0ac56b9352d6a01b1ea128d64cc4305bc1e/MathlibExt/GameTheory/PeerPrediction/CommonPrior.lean#L76): the game [`game`](https://github.com/facebookresearch/atlas-lean/blob/c6421f1d84662ec931536daeb167740472defb56/MathlibExt/GameTheory/PeerPrediction/Mechanism.lean#L135) with payments [`payment`](https://github.com/facebookresearch/atlas-lean/blob/c6421f1d84662ec931536daeb167740472defb56/MathlibExt/GameTheory/PeerPrediction/Mechanism.lean#L100), [`condInterim_deviate_lt`](https://github.com/facebookresearch/atlas-lean/blob/c6421f1d84662ec931536daeb167740472defb56/MathlibExt/GameTheory/PeerPrediction/Mechanism.lean#L198) (a false announcement loses strictly), [`isBayesNash_truthful`](https://github.com/facebookresearch/atlas-lean/blob/c6421f1d84662ec931536daeb167740472defb56/MathlibExt/GameTheory/PeerPrediction/Mechanism.lean#L210), [`isBayesNash_truthful_and_condInterim_lt_of_isStrictlyProper`](https://github.com/facebookresearch/atlas-lean/blob/c6421f1d84662ec931536daeb167740472defb56/MathlibExt/GameTheory/PeerPrediction/Mechanism.lean#L223) and [`isBayesNash_truthful_and_condInterim_lt_logRule`](https://github.com/facebookresearch/atlas-lean/blob/c6421f1d84662ec931536daeb167740472defb56/MathlibExt/GameTheory/PeerPrediction/Mechanism.lean#L236) (Proposition 1, for strictly proper rules and for the logarithmic rule), and [`condInterim_deviate_eq_of_peerPosterior_eq`](https://github.com/facebookresearch/atlas-lean/blob/c6421f1d84662ec931536daeb167740472defb56/MathlibExt/GameTheory/PeerPrediction/Mechanism.lean#L248) (the tie when two signals give the same peer forecast).

### Week 7 exercises

Exercise 7.1 (compute). In the fixture, compute the expected penalty for a rater with signal $1$ who announces $0$, under the logarithmic rule and under the quadratic rule $Q$ of Week 3. In MRZ's example compute the expected log scores of an honest $l$ and of announcing $h$ after $l$.

Exercise 7.2 (derive). Show that the logarithmic penalty is the divergence $\mathrm{KL}(g(\cdot\mid s) \,\|\, g(\cdot\mid s'))$ and the quadratic penalty is $\tfrac12 \sum_t (g(t\mid s) - g(t\mid s'))^2$. Then check Proposition 1 for three raters on a cycle, $r(1) = 2$, $r(2) = 3$, $r(3) = 1$.

Exercise 7.3 (test a stronger claim). Claim A: Proposition 1 holds with "proper" in place of "strictly proper". Claim B: truthful reporting is strict whenever likelihoods are positive. Test both, B with likelihood $1/2$ in both states.

### Week 7 solutions

Solution 7.1. Here $g(\cdot\mid 1) = (5/8, 3/8)$ and $g(\cdot \mid 0) = (3/8, 5/8)$, listing signal $1$ first. Logarithmic: truthful $\tfrac58\log\tfrac58 + \tfrac38\log\tfrac38$, false $\tfrac58 \log\tfrac38 + \tfrac38\log\tfrac58$, penalty $\tfrac58\log\tfrac53 + \tfrac38 \log\tfrac35 = \tfrac14\log\tfrac53 \approx 0.1277$. Quadratic: $\tfrac12\big((\tfrac58 - \tfrac38)^2 + (\tfrac38 - \tfrac58)^2\big) = \tfrac12 \cdot \tfrac18 = \tfrac1{16}$. In MRZ's example, with exact forecasts $g(h\mid l) \approx 0.5357$ and $g(h \mid h) \approx 0.7115$, honest $l$ earns $\approx -0.691$ and announcing $h$ earns $\approx -0.760$; MRZ print $-0.69$ and $-0.75$ because they use the rounded forecasts $0.54$ and $0.71$, with which the second value is $-0.754$. Either way honesty wins.

Solution 7.2. By Week 5 the logarithmic difference is $\sum_t g(t\mid s) \log\frac{g(t\mid s)}{g(t\mid s')}$, and by Week 3 the quadratic one is half the squared distance between the forecasts. On the cycle, each rater's payment depends only on her own announcement and that of a different rater, and the proof above never used anything else: given that rater $2$ is truthful, rater $1$'s best response is truthful, and so on around the cycle. Every rater faces the same one-rater problem, so truthful reporting is a strict equilibrium.

Solution 7.3. Claim A is false as a statement about strictness: the constant rule is proper, every announcement then earns the same, and truthful reporting is an equilibrium only weakly. Claim B is false: with likelihood $1/2$ in both states $g(\cdot\mid 0) = g(\cdot \mid 1)$, both announcements earn exactly the same expected payment under any rule, and truthful reporting is not strict. Strictness comes from two places, strict propriety and stochastic relevance, and each is needed.

## Week 8: Uninformative equilibria

Objectives. Show that in the same relevant-signal model everyone announcing one fixed label is a strict equilibrium. Compare its payoff with the truthful equilibrium's. Distinguish this second counterexample from the irrelevant-signal tie of Week 7, and focality from uniqueness.

Prerequisites. Week 7. Reading: MRZ §2.1, the remark after Proposition 1 and its footnote; Y. Kong, K. Ligett and G. Schoenebeck, [Putting Peer Prediction Under the Micro(economic)scope and Making Truth-telling Focal](https://arxiv.org/abs/1603.07319), WINE 2016, abstract and §1.

If every reference rater announces $1$ whatever her signal, rater $i$'s payment is $S(g(\cdot\mid a_i), 1)$ with certainty. In the fixture under the logarithmic rule, announcing $1$ pays $\log g(1\mid 1) = \log\tfrac58$ and announcing $0$ pays $\log g(1 \mid 0) = \log\tfrac38$, so announcing $1$ is the unique best response at both signals: the all-$1$ profile is a strict equilibrium, and so is the all-$0$ profile. It differs from truthful reporting at signal $0$, and it carries no information. Its payoff is higher: every rater earns $\log\tfrac58 \approx -0.470$, while truthful reporting earns $\tfrac58\log\tfrac58 + \tfrac38\log\tfrac38 \approx -0.662$. Kong, Ligett and Schoenebeck classify the equilibria of peer prediction with binary signals and, in the symmetric binary setting, modify the mechanism so that truthful reporting pays more than every other equilibrium. That makes truth focal; it does not make it the only equilibrium.

Lean declarations. In [`MathlibExt.GameTheory.PeerPrediction.SignalModel`](https://github.com/facebookresearch/atlas-lean/blob/f6a2d0ac56b9352d6a01b1ea128d64cc4305bc1e/MathlibExt/GameTheory/PeerPrediction/CommonPrior.lean#L76): [`isBayesNash_constant_iff`](https://github.com/facebookresearch/atlas-lean/blob/c6421f1d84662ec931536daeb167740472defb56/MathlibExt/GameTheory/PeerPrediction/Mechanism.lean#L290), which says that everyone announcing $k$ is an equilibrium exactly when no announcement earns more than $k$ against the announcement $k$.

### Week 8 exercises

Exercise 8.1 (compute). In the fixture compute each rater's expected payment in the all-$1$ profile and in the truthful profile, under the logarithmic rule and under $Q$.

Exercise 8.2 (derive). For any binary model of the Week 6 kind, show $g(1\mid 1) \ge P(1) \ge g(1 \mid 0)$, with strict inequalities exactly when $f(1\mid\theta)$ is not constant across the states that have positive prior. Conclude that under the logarithmic rule or $Q$ the all-$1$ profile is always an equilibrium, strict when signals are relevant.

Exercise 8.3 (test a stronger claim). Claim: when the truthful equilibrium is strict, it is the only equilibrium, or at least the best-paying one. Test it, and explain why this is not the same counterexample as the tie in Week 7.

### Week 8 solutions

Solution 8.1. Logarithmic: all-$1$ pays $\log\tfrac58 \approx -0.4700$ and truthful pays $-\big(\tfrac58\log\tfrac85 + \tfrac38\log\tfrac83\big) \approx -0.6616$. Quadratic: all-$1$ pays $Q((5/8,3/8), 1) = \tfrac58 - \tfrac12(\tfrac{25}{64} + \tfrac9{64}) = \tfrac{23}{64}$, and truthful pays $\tfrac12\sum_t g(t\mid s)^2 = \tfrac12 \cdot \tfrac{34}{64} = \tfrac{17}{64}$ at either signal. Under both rules the uninformative profile pays more.

Solution 8.2. Write $\phi(\theta) = f(1\mid\theta)$ and $\mathbb{E}$ for the prior expectation over states. Then $P(1) = \mathbb{E}\phi$, $P(1,1) = \mathbb{E}\phi^2$ and $P(0,1) = \mathbb{E}\phi - \mathbb{E}\phi^2$. So $g(1\mid 1) = \mathbb{E}\phi^2/\mathbb{E}\phi \ge \mathbb{E}\phi$ because $\mathbb{E}\phi^2 \ge (\mathbb{E}\phi)^2$, and $g(1 \mid 0) = (\mathbb{E}\phi - \mathbb{E}\phi^2)/(1 - \mathbb{E}\phi) \le \mathbb{E}\phi$ for the same reason. Both are strict exactly when $\phi$ has positive variance under the prior, which for binary signals is stochastic relevance. Against an all-$1$ population a rater's payment is $S(g(\cdot \mid a), 1)$; it is $\log g(1\mid a)$ for the logarithmic rule, and $2g(1\mid a) - g(1\mid a)^2 - \tfrac12$ for $Q$, both increasing in $g(1 \mid a)$ on $[0,1]$. So announcing $1$ is a best response at every signal, uniquely when signals are relevant.

Solution 8.3. False on both counts: in the fixture truthful reporting is strict (Week 7), the all-$1$ profile is another strict equilibrium, and it pays more. The Week 7 tie came from irrelevant signals, where every profile ties; here signals are relevant, truthful reporting is strictly optimal against truthful peers, and the trouble is a second equilibrium against constant peers.

## Week 9: The Bayesian truth serum and its payment

Objectives. State Prelec's model and payment exactly: a countably infinite population, a common prior over the population distribution of answers, impersonally informative answers, and the score of Eq. (2) with the information score of Eq. (1). Work in a finite-state limiting version: compute truthful predictions, information scores and prediction scores. Show that changing the average or the order of arguments changes the mechanism.

Prerequisites. Weeks 5 and 6; the [extended logarithmic rule](../proper-scoring-rules/log-rule.md) and [when its expectation is $-\infty$](../proper-scoring-rules/expected-score-log-rule-eq-bot-iff.md). Reading: P, the model, Eqs. (1) and (2), and the coin example, pp. 462–463.

P's model. Each respondent's truthful answer to an $m$-way question is a type $t$. The population distribution of answers, $\omega$, is unknown; respondents share a prior over $\omega$, form posteriors by Bayes' rule, and two respondents have the same posterior exactly when they have the same answer. Each respondent reports an answer and a prediction $y$ of the population distribution of answers. With endorsement indicators $x^r_k$, P sets

$$\bar x_k = \lim_{n\to\infty} \frac1n \sum_{r=1}^n x^r_k, \qquad \log \bar y_k = \lim_{n\to\infty} \frac1n\sum_{r=1}^n \log y^r_k,$$

so $\bar y$ is a geometric, not arithmetic, average. The information score of answer $k$ is $\log(\bar x_k/\bar y_k)$ (Eq. (1)), and respondent $r$'s total score is

$$u^r = \sum_k x^r_k \log\frac{\bar x_k}{\bar y_k} + \alpha \sum_k \bar x_k \log\frac{y^r_k}{\bar x_k}, \qquad \alpha \ge 0 \quad \text{(Eq. (2))}.$$

P's Eq. (2) allows $\alpha \ge 0$; Theorem T1 (Week 10) takes $\alpha > 0$, and so does this course from here on.

P states the results for a countably infinite population because a single answer must not move the frequencies: one indicator, or one finite term $\log y^r_k$, does not change a limit of averages. A prediction with $y^r_k = 0$ is different, since $\log 0 = -\infty$ is not a finite term, and an average that included it would be $-\infty$, not unchanged. This is a different mechanism from MRZ, whose payments use a prior the designer knows, and from later variants for finite populations.

The course's finite-state limiting version. Fix finitely many states $w$ with prior $\pi(w) > 0$; each state is a distribution $\omega^w$ on the answers with every $\omega^w_k > 0$; types are independent draws from $\omega^w$ given $w$. Under truthful answering the empirical frequencies are $\bar x = \omega^w$. A type-$t$ respondent's posterior and truthful prediction are

$$\pi(w\mid t) \propto \pi(w)\,\omega^w_t, \qquad m^t_k = \sum_w \pi(w \mid t)\, \omega^w_k = \mathbb{E}[\bar x_k \mid t],$$

and under truthful predictions $\log \bar y_k = \sum_s \omega^w_s \log m^s_k$. The frequencies $\bar x$ and the geometric means $\bar y$ faced by a respondent are the limiting aggregates of the other respondents' truthful reports, which leave her own report out. That agrees with P's limits whenever every prediction is positive; leaving the focal respondent out is this version's extension of P's definition, used only so that her own zero prediction has a meaning at the boundary. Her own prediction may be any point of the simplex. A positive prediction earns a finite prediction score; a prediction with $y_k = 0$ at an answer with positive frequency earns $-\infty$, as for the extended logarithmic rule, and in this version every frequency is positive. The fixture has two equally likely states with $\omega^A = (3/4, 1/4)$ and $\omega^B = (1/4,3/4)$, listing answer $1$ first.

Lean declarations. In `MathlibExt.GameTheory.BayesianTruthSerum`, on the signal model of Week 6 with states as population distributions: [`informationScore`](https://github.com/facebookresearch/atlas-lean/blob/9ca83691f02b930e8934cd40f76603d1d6fcfbf5/MathlibExt/GameTheory/BayesianTruthSerum.lean#L301), [`predictionScore`](https://github.com/facebookresearch/atlas-lean/blob/9ca83691f02b930e8934cd40f76603d1d6fcfbf5/MathlibExt/GameTheory/BayesianTruthSerum.lean#L312), [`score`](https://github.com/facebookresearch/atlas-lean/blob/9ca83691f02b930e8934cd40f76603d1d6fcfbf5/MathlibExt/GameTheory/BayesianTruthSerum.lean#L326), [`logGeoMean`](https://github.com/facebookresearch/atlas-lean/blob/9ca83691f02b930e8934cd40f76603d1d6fcfbf5/MathlibExt/GameTheory/BayesianTruthSerum.lean#L337), [`answerFreq`](https://github.com/facebookresearch/atlas-lean/blob/9ca83691f02b930e8934cd40f76603d1d6fcfbf5/MathlibExt/GameTheory/BayesianTruthSerum.lean#L342), and [`predictionScore_eq_bot`](https://github.com/facebookresearch/atlas-lean/blob/9ca83691f02b930e8934cd40f76603d1d6fcfbf5/MathlibExt/GameTheory/BayesianTruthSerum.lean#L373) for a prediction that gives an occurring answer probability zero.

### Week 9 exercises

Exercise 9.1 (compute). In the fixture compute $m^1$ and $m^0$, and the information score of answer $1$ in state $A$ under truthful play. Recompute that score with the arithmetic average of predictions. Then check P's coin example: the coin is fair or always shows heads, each with prior $1/2$; find the posterior probability of fairness after heads and the predicted frequency of tails.

Exercise 9.2 (derive). Show that the expected prediction score of a type-$t$ respondent who predicts $y$ falls short of the truthful prediction's by $\alpha\,\mathrm{KL}(m^t \,\|\, y)$, and that any $y$ with a zero coordinate earns $-\infty$.

Exercise 9.3 (test a stronger claim). Claim A: the arithmetic average of predictions gives the same incentives. Test it with three answers, two equally likely states $\omega^A = (0.1, 0.1, 0.8)$ and $\omega^B = (0.3, 0.6, 0.1)$, and a respondent of type $2$ comparing answers $2$ and $1$. Claim B: exchanging the roles of actual and predicted frequencies in the prediction score, $\alpha\sum_k y_k \log(\bar x_k / y_k)$, is harmless. Test it in the fixture.

### Week 9 solutions

Solution 9.1. $P(1) = \tfrac12(\tfrac34 + \tfrac14) = \tfrac12$, $\pi(A\mid 1) = \tfrac34$, so $m^1 = \tfrac34\,\omega^A + \tfrac14\,\omega^B = (5/8, 3/8)$ and by symmetry $m^0 = (3/8, 5/8)$, the forecasts of Week 6. In state $A$, $\log \bar y_1 = \tfrac34\log\tfrac58 + \tfrac14\log\tfrac38$, so the information score of answer $1$ is $\log\tfrac34 - \tfrac34\log\tfrac58 - \tfrac14\log\tfrac38 \approx 0.3100$. The arithmetic average is $\tfrac34\cdot\tfrac58 + \tfrac14\cdot\tfrac38 = \tfrac9{16}$, giving $\log\tfrac{3/4}{9/16} = \log\tfrac43 \approx 0.2877$: a different number from the same reports. Coin: $\Pr(\text{heads}) = \tfrac12\cdot\tfrac12 + \tfrac12 = \tfrac34$, so $\Pr(\text{fair}\mid\text{heads}) = \tfrac{1/4}{3/4} = \tfrac13$ and the predicted frequency of tails is $\tfrac13 \cdot \tfrac12 = \tfrac16$, as P computes. P's coin example lies outside the finite-state limiting version, whose states give every answer positive probability: the always-heads state gives tails probability zero. It illustrates the inference, not the theorem's hypotheses.

Solution 9.2. One respondent's prediction does not enter $\bar x$, so her expected prediction score is $\alpha\,\mathbb{E}\big[\sum_k \omega_k\log y_k - \sum_k \omega_k \log\omega_k \mid t\big] = \alpha\sum_k m^t_k \log y_k - \alpha\,\mathbb{E}[\sum_k\omega_k\log\omega_k \mid t]$, using $\mathbb{E}[\omega_k \mid t] = m^t_k$. The second term does not depend on $y$, so for a prediction with every $y_k > 0$ the truthful prediction's advantage is $\alpha\sum_k m^t_k \log(m^t_k / y_k) = \alpha\,\mathrm{KL}(m^t\,\|\,y) \ge 0$, finite, with equality only at $y = m^t$, by Gibbs' inequality. If some $y_k = 0$, the term $\bar x_k \log y_k$ has a positive weight in every state, so the prediction score is $-\infty$; correspondingly $\mathrm{KL}(m^t\,\|\,y) = +\infty$, because $m^t_k > 0$ and $y$ misses that answer. The divergence is finite only for predictions with full support.

Solution 9.3. Claim A is false. After answer $2$, $\pi(A\mid 2) = \tfrac{0.1}{0.1 + 0.6} = \tfrac17$, and the truthful predictions are $m^1 = (1/4, 19/40, 11/40)$, $m^2 = (19/70, 37/70, 1/5)$ and $m^3 = (11/90, 14/90, 65/90)$. With the arithmetic average, the information scores of answers $1$ and $2$ are about $-0.4049$ and $-0.8100$ in state $A$, and $0.1820$ and $0.2332$ in state $B$; so answering $2$ instead of $1$ changes the expected score of a type-$2$ respondent by $\tfrac17(-0.4051) + \tfrac67(0.0512) \approx -0.0140$, and lying pays. With P's geometric average the scores are about $-0.3520, -0.6758$ in $A$ and $0.2045, 0.2811$ in $B$, and the change is $\tfrac17(-0.3238) + \tfrac67(0.0766) \approx +0.0194$, so truth pays, as Week 10 proves. Claim B is false too: for fixed $t$, $\mathbb{E}[\sum_k y_k \log(\omega_k / y_k)\mid t] = \sum_k y_k\,\mathbb{E}[\log\omega_k\mid t] - \sum_k y_k \log y_k$ is maximized at $y_k \propto \exp \mathbb{E}[\log\omega_k \mid t]$, not at $m^t$. In the fixture, $\mathbb{E}[\log\omega_1 \mid 1] - \mathbb{E}[\log\omega_0\mid 1] = (\tfrac34 - \tfrac14)\log 3 = \tfrac12\log 3$, so the optimum has $y_1/y_0 = \sqrt3$, that is $y_1 = \sqrt3/(1+\sqrt3) \approx 0.634 \ne \tfrac58$.

## Week 10: Why truth-telling is an equilibrium of the truth serum

Objectives. State P's Theorem T1 in P's model, and prove it in the finite-state limiting version of Week 9. Derive the expected information advantage of the true answer as a difference of two divergences, prove it nonnegative from the log-sum inequality, add the prediction advantage, and conclude that no paired deviation pays. Treat the boundary, the collapse of posteriors, non-uniqueness, and the limits of the claim.

Prerequisites. Week 9; [Gibbs' inequality](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy-le-cross-entropy.md) and [its equality case](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/cross-entropy-eq-shannon-entropy-iff.md). Reading: P p. 463, conditions (i)–(iii) and T1–T3.

Theorem T1 (P, p. 463). Assume that (i) every respondent forms a posterior over the population distribution $\omega$ by Bayes' rule from a common prior; (ii) two respondents' posteriors agree exactly when their answers agree; and (iii) scores are computed by Eq. (2). Then truth-telling, meaning truthful answers and predictions $y^r = \mathbb{E}[\omega \mid t^r]$, is a Nash equilibrium for every $\alpha > 0$: it maximizes the expected total score of every respondent who believes the others respond truthfully. T2 and T3 add that equilibrium information scores are nonnegative and highest at truth-telling, and that $\alpha = 1$ makes the game zero-sum. The claim is about P's infinite-population game; nothing below is a statement about finite samples or about convergence to the limit.

Information advantage. Let a respondent of type $a$ answer $b$ and predict $y$, while everyone else is truthful. Her deviation moves neither $\bar x = \omega^w$ nor $\bar y$. Writing $\pi_a = \pi(\cdot\mid a)$ and using $\mathbb{E}[\omega_s \mid a] = m^a_s$,

$$\Delta_{\mathrm{info}} = \mathbb{E}\Big[\log\frac{\omega_a}{\omega_b} \,\Big|\, a\Big] - \sum_s m^a_s \log\frac{m^s_a}{m^s_b}.$$

By Bayes' rule $\omega^w_a / \omega^w_b = \frac{\pi_a(w)}{\pi_b(w)} \cdot \frac{P(a)}{P(b)}$, and by the symmetry of the pair law $m^s_a / m^s_b = \frac{P(s,a)}{P(s,b)} = \frac{m^a_s}{m^b_s}\cdot\frac{P(a)}{P(b)}$. Substituting, the two $\log(P(a)/P(b))$ terms cancel because $\sum_s m^a_s = 1$, and

$$\Delta_{\mathrm{info}} = \mathrm{KL}(\pi_a \,\|\, \pi_b) - \mathrm{KL}(m^a \,\|\, m^b).$$

Contraction. The predictions are the posteriors passed through one channel, $m^a_s = \sum_w \pi_a(w)\,\omega^w_s$. The log-sum inequality, $\sum_w u_w \log\frac{u_w}{v_w} \ge U \log\frac UV$ for $u_w \ge 0$, $v_w > 0$, $U = \sum_w u_w > 0$, $V = \sum_w v_w$, follows from Gibbs' inequality, since the difference of its sides is $U\,\mathrm{KL}(u/U \,\|\, v/V)$. Apply it for each $s$ with $u_w = \pi_a(w)\,\omega^w_s$ and $v_w = \pi_b(w)\,\omega^w_s$, and sum over $s$ using $\sum_s \omega^w_s = 1$:

$$\mathrm{KL}(\pi_a\,\|\,\pi_b) = \sum_s \sum_w \pi_a(w)\,\omega^w_s \log\frac{\pi_a(w)}{\pi_b(w)} \ \ge\ \sum_s m^a_s \log\frac{m^a_s}{m^b_s} = \mathrm{KL}(m^a\,\|\,m^b).$$

No step assumes the conclusion; the inequality is the information lost through the common likelihood. Equality needs $\pi_a(w)/\pi_b(w)$ constant in $w$, because every $\omega^w_s$ is positive, so it holds only when $\pi_a = \pi_b$. An equivalent proof conditions on a peer's answer instead.

Conclusion. Adding Week 9's prediction advantage, the truthful pair beats the deviation $(b, y)$ by

$$\big[\mathrm{KL}(\pi_a\,\|\,\pi_b) - \mathrm{KL}(m^a\,\|\,m^b)\big] + \alpha\,\mathrm{KL}(m^a\,\|\,y) \ \ge\ 0 .$$

This covers every unilateral deviation at once: a prediction-only deviation ($b = a$), an answer-only one ($y = m^a$), and both together. For a prediction with full support every term is finite. A prediction with a zero coordinate scores $-\infty$, and then $\mathrm{KL}(m^a\,\|\,y) = +\infty$, so the inequality holds in the extended sense. With full-support priors and interior states every posterior is positive, so the two divergences in the bracket are always finite. Under condition (ii) the bracket is positive for $b \ne a$, so in the finite-state limiting version a false answer strictly loses; T1 as P states it asserts a Nash equilibrium.

Lean declarations. In `MathlibExt.GameTheory.BayesianTruthSerum`: [`informationGap_eq`](https://github.com/facebookresearch/atlas-lean/blob/9ca83691f02b930e8934cd40f76603d1d6fcfbf5/MathlibExt/GameTheory/BayesianTruthSerum.lean#L461) (the difference of divergences), [`peerKL_le_stateKL`](https://github.com/facebookresearch/atlas-lean/blob/9ca83691f02b930e8934cd40f76603d1d6fcfbf5/MathlibExt/GameTheory/BayesianTruthSerum.lean#L271) and [`peerKL_lt_stateKL`](https://github.com/facebookresearch/atlas-lean/blob/9ca83691f02b930e8934cd40f76603d1d6fcfbf5/MathlibExt/GameTheory/BayesianTruthSerum.lean#L282) (the contraction and its strict case), [`predictionGap_eq`](https://github.com/facebookresearch/atlas-lean/blob/9ca83691f02b930e8934cd40f76603d1d6fcfbf5/MathlibExt/GameTheory/BayesianTruthSerum.lean#L512), [`truthfulBayesNash`](https://github.com/facebookresearch/atlas-lean/blob/9ca83691f02b930e8934cd40f76603d1d6fcfbf5/MathlibExt/GameTheory/BayesianTruthSerum.lean#L602) (T1 in this model) and [`strictTruthfulBayesNash`](https://github.com/facebookresearch/atlas-lean/blob/9ca83691f02b930e8934cd40f76603d1d6fcfbf5/MathlibExt/GameTheory/BayesianTruthSerum.lean#L623) (the strict version when posteriors differ).

### Week 10 exercises

Exercise 10.1 (compute). In the fixture compute the information advantage of answering $1$ over answering $0$ for a type-$1$ respondent, and the cost $\alpha\,\mathrm{KL}(m^1\,\|\,y)$ of the prediction-only deviation $y = (1/2,1/2)$.

Exercise 10.2 (derive). Carry out the two substitutions that turn $\Delta_{\mathrm{info}}$ into a difference of divergences, and prove the log-sum inequality from Gibbs' inequality.

Exercise 10.3 (test a stronger claim). Claim A: truth-telling is the unique equilibrium. Test it in the fixture with everyone answering the opposite of their type. Claim B: distinct answers always earn distinct expected information scores. Test it with three answers and equally likely states $\omega^A = (0.2,0.2,0.6)$, $\omega^B = (0.3,0.3,0.4)$, comparing answers $1$ and $2$.

### Week 10 solutions

Solution 10.1. $\pi_1 = (3/4, 1/4)$ and $\pi_0 = (1/4, 3/4)$ over $(A,B)$, so $\mathrm{KL}(\pi_1\,\|\,\pi_0) = \tfrac34\log 3 + \tfrac14\log\tfrac13 = \tfrac12\log 3 \approx 0.5493$, and $\mathrm{KL}(m^1\,\|\,m^0) = \tfrac58\log\tfrac53 + \tfrac38\log\tfrac35 = \tfrac14\log\tfrac53 \approx 0.1277$. The advantage is $\tfrac12\log 3 - \tfrac14\log\tfrac53 \approx 0.4216$. Directly from Week 9: in state $A$ the information scores of answers $1$ and $0$ are about $0.3100$ and $-0.5332$, and $B$ mirrors them, so the advantage is $\tfrac34(0.8432) + \tfrac14(-0.8432) = 0.4216$. The prediction-only cost is $\alpha(\tfrac58\log\tfrac54 + \tfrac38\log\tfrac34) \approx 0.0316\,\alpha$.

Solution 10.2. $\mathbb{E}[\log(\omega_a/\omega_b)\mid a] = \sum_w \pi_a(w)\log\frac{\pi_a(w)}{\pi_b(w)} + \log\frac{P(a)}{P(b)} = \mathrm{KL}(\pi_a\,\|\,\pi_b) + \log\frac{P(a)}{P(b)}$, because $\pi_a(w) = \pi(w)\omega^w_a/P(a)$. Likewise $m^s_a = P(s,a)/P(s)$ and $P(s,a) = P(a)\,m^a_s$, so $\sum_s m^a_s\log\frac{m^s_a}{m^s_b} = \mathrm{KL}(m^a\,\|\,m^b) + \log\frac{P(a)}{P(b)}$. Subtracting gives the identity. For the log-sum inequality, $\sum_w u_w\log\frac{u_w}{v_w} - U\log\frac UV = U\sum_w \frac{u_w}{U}\log\frac{u_w/U}{v_w/V} = U\,\mathrm{KL}(u/U\,\|\,v/V) \ge 0$.

Solution 10.3. Claim A is false. If everyone answers the opposite of their type and predicts the correspondingly swapped frequencies, the game is truthful play in the model with the two answer labels exchanged; Eq. (2) treats labels symmetrically, so the same argument shows no unilateral deviation pays, and payoffs are unchanged. T1 claims an equilibrium, not uniqueness. Claim B is false when condition (ii) fails: here $\omega^w_1/\omega^w_2 = 1$ in both states, so $\pi_1 = \pi_2 = (2/5, 3/5)$, $m^1 = m^2 = (0.26, 0.26, 0.48)$, and the information advantage of answer $1$ over answer $2$ is $0 - 0 = 0$. The posteriors collapse, and the information score cannot separate the two answers.
