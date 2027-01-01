# Pull counts of the optimal arm under Bernoulli Thompson sampling

Let $K \ge 2$, and consider a [Bernoulli bandit](bernoulli-environment.md) with $K$ arms of means
$\mu_1, \dots, \mu_K$, numbered so that $\mu_1 > \mu_2 \ge \dots \ge \mu_K$: arm $1$ is the only arm of largest
[mean](../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/canonical-bandit-model/mean.md). Run [Thompson sampling](thompson-sampling.md) with uniform priors, and for
$t \ge 1$ let $N_{1,t}$ be the [number of pulls](../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/canonical-bandit-model/pull-count.md) of arm $1$ in the rounds
$1, \dots, t$, under the [law of the run](../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/stochastic-k-armed-bandits-canonical-history-law-and-regret.md). Then there are a
constant $b \in (0, 1)$, depending on $\mu_1$ and $\mu_2$ only, and a constant $C_b < \infty$, depending on $K$, $\mu_1$
and $\mu_2$, such that

$$
\sum_{t=1}^{\infty} \mathbb{P}\big(N_{1,t} \le t^{b}\big) \le C_b.
$$

## Depends on

- [Bernoulli Thompson sampling](thompson-sampling.md)
- [Bernoulli bandit](bernoulli-environment.md)
- [Mean of an arm](../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/canonical-bandit-model/mean.md)
- [Pull count of an arm](../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/canonical-bandit-model/pull-count.md)
- [Stochastic k-armed bandits: canonical history law](../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/stochastic-k-armed-bandits-canonical-history-law-and-regret.md)

## Proof depends on


- [Beta posterior lower-tail moment at low success counts](../conjugate-posteriors-and-finite-model-bayes-rule/beta-posterior-tail-low-success-count.md)

## Expansion

The linked beta posterior moment estimate isolates the low-success-count contribution in the proof of Lemma 3. The remaining proof steps are:

- Complete Lemma 3 (p. 9; Section 3.4, pp. 11–13): bound the complementary success counts, handle the endpoint $\mu_1=1$ separately, and justify applying the fixed-posterior calculation to the random intervals used in Section 3.3. Conditioning on a selected interval does not by itself preserve independence of the draws.
- Supply a proof of Lemma 4 (p. 9), the concentration bound for samples of saturated suboptimal arms. The paper states the estimate and refers to an adaptation of Lemma 2 of Agrawal and Goyal (COLT 2012).
- Supply a proof of the integer-parameter beta distribution-function identity in terms of a binomial upper tail. Section 2 (p. 3) recalls the identity, and Section 3.4 (p. 11) applies it in the calculation underlying the linked low-success-count estimate.
- Link the one-step binomial distribution-function inequality used in that estimate (Section 3.4, p. 12): $F_{j+1,y}(s)\ge(1-y)F_{j,y}(s)$, where $F_{n,y}(s)$ is the probability of at most $s$ successes in $n$ independent Bernoulli trials with success probability $y$.
- Supply the binomial median result used on p. 12: a binomial law with $j$ trials and parameter $y$ has an integer median in $\{\lfloor jy\rfloor,\lceil jy\rceil\}$, so its distribution function is at least $1/2$ at and above $\lceil jy\rceil$.

## Sources

- E. Kaufmann, N. Korda and R. Munos, "Thompson Sampling: An Asymptotically Optimal Finite-Time Analysis", in *Algorithmic Learning Theory (ALT 2012)*, Lecture Notes in Computer Science 7568, Springer, 2012, 199–213; the version read is arXiv:1205.4217v2, whose numbering and pages are used here, <https://arxiv.org/abs/1205.4217v2>: Section 2, the numbering of the arms and the uniform priors (p. 3), and Section 3.1, Proposition 1 (p. 4), proved in Section 3.3 (pp. 8–11) with Lemmas 3 and 4 (p. 9) and Section 3.4 (pp. 11–12). Proposition 1 states that $C_b$ depends on $\mu_1$ and $\mu_2$ only; the page lets it depend on $K$ as well, as the bound at the end of the proof does (Step 8, p. 11).
