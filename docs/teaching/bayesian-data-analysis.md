# Bayesian data analysis: from a prior to checked predictions

Three of four reads succeeded. Would you square the chance of one more success to predict two in a row? The answer turns on whether both reads share one unknown rate. Work through the course with a tally sheet or a few lines of code. By the end, you should be able to report a predictive probability, show how much it depends on the prior, and point to an observation that the model struggles to reproduce.

**Before starting.** You need conditional probability, independence, expectation, variance, and integrals of polynomials on $[0,1]$. Start with the [finite Bayes update](../../blueprint/roadmap/Probability/bayesian-statistics/bayes-updating-and-posterior-consistency-for-fin/finite-posterior/finite-posterior.md): with positive evidence, multiply each prior weight by its likelihood and normalize. The continuous calculation below replaces the normalizing sum by an integral. No sampling software is required.

**Course scope.** [Duke STA 360L](https://stat.duke.edu/courses/bayesian-inference-and-modern-statistical-methods-2) places priors, posteriors, multilevel models and model checking together. [Aalto's Bayesian Data Analysis course](https://avehtari.github.io/BDA_course_Aalto/index.html) emphasizes computation and predictive evaluation. This upper-division route borrows their workflow, not their full syllabi. Its calculations are exact, so simulation can be used to understand the model rather than to diagnose a Markov chain.

## 1. Write down what one observation means

Suppose a tester receives a 1 for a successful read and a 0 otherwise. Four reads are scheduled in advance; keep their order. Our first model says that given **one shared** rate $p$, each read, including the future ones, is independently Bernoulli with probability $p$. Thus an ordered sequence with $s$ successes has likelihood $p^s(1-p)^{4-s}$; if only its count is reported, its probability includes the factor $\binom{4}{s}$. The factor is constant in $p$, so it does not change the posterior. Order still matters for checking whether the independence assumption was sensible. See [*Bayes Rules!*, §§3.2–3.4](https://www.bayesrulesbook.com/chapter-3.html#the-binomial-data-model-likelihood-function).

## 2. Choose a prior by inspecting the data it predicts

Before looking at the four reads, try $p\sim\mathrm{Beta}(1,1)$, uniform on $[0,1]$. This expresses uncertainty about **one rate**, not four independent fair-coin forecasts. To simulate a prior predictive batch, draw $p$ once from the prior, generate four reads, and record their sum. Repeat with a fresh $p$ for each batch. From the [beta-binomial count law](../../blueprint/roadmap/Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/beta-binomial/README.md), each count from 0 through 4 has probability $1/5$. Thus all four succeeding or all four failing has probability $2/5$. Would batches that extreme really be so common under your prior information? If not, try a prior concentrated nearer the middle and repeat **before** fitting. This is a prior predictive plausibility check, not a test on the four observed reads. See [“Tuning the Beta prior”](https://www.bayesrulesbook.com/chapter-3.html#tuning-the-beta-prior) and [“Prior predictive checks”](https://mc-stan.org/docs/stan-users-guide/posterior-predictive-checks.html#prior-predictive-checks).

## 3. Capstone: update on three successes and predict two more

The update multiplies the uniform prior density by a likelihood proportional to $p^3(1-p)$. Since $\int_0^1 p^3(1-p)\,dp=1/20$, the posterior density is $20p^3(1-p)$ on $[0,1]$: **$\mathrm{Beta}(4,2)$**. The [conjugacy result](../../blueprint/roadmap/ComputerScience/machine-learning/bayesian-inference-and-sampling/conjugate-priors/posterior-binomial-kernel-beta-measure.md) gives the same answer by adding three successes and one failure to the two prior shapes.

For one further trial, the [predictive success probability](../../blueprint/roadmap/ComputerScience/machine-learning/bayesian-inference-and-sampling/conjugate-priors/posterior-predictive-beta-measure.md) is the posterior mean, $4/6=2/3$. For two further trials, their conditional chance of both succeeding is $p^2$. Average **that** probability over the posterior:

$$
\Pr(11\mid y)=20\int_0^1 p^5(1-p)\,dp=20(1/6-1/7)=10/21.
$$

Check without integrals: the first success has probability $4/6$; **conditional on that success**, the second has probability $5/7$. The product is again $10/21$. Plugging the posterior mean into both factors instead gives $(2/3)^2=4/9$. The difference, $10/21-4/9=2/63$, is precisely the posterior variance of $p$: both trials share the same uncertain rate. They are independent given $p$, not after averaging over $p$. If the rate were **known** to be $2/3$, the product $4/9$ would be right. In simulation, drawing a new posterior rate for each of the two trials makes the same mistake as the plug-in calculation. See [*Bayes Rules!*, §3.4, equations (3.10)–(3.11)](https://www.bayesrulesbook.com/chapter-3.html#ch3-bbmodel) and Gelman et al., [*Bayesian Data Analysis*, 3rd ed., §1.3, equation (1.4)](https://users.aalto.fi/~ave/BDA3.pdf#page=17).

## 4. Check a feature the fitted count does not see

Start a **separate** example: eight ordered reads are `10101010`. Under the same uniform-prior, constant-rate model the count alone gives $p\mid y\sim\mathrm{Beta}(5,5)$. Suppose the tester is meant to behave independently from read to read. Choose $T(y)$ to count changes between adjacent reads; the observed value is seven, the largest possible. Replicate the **whole eight-read sequence** at one posterior draw of $p$, then compare its $T$ with seven. Here is the experiment in Python:

```python
from random import Random
rng = Random(17)
y = (1, 0, 1, 0, 1, 0, 1, 0)
def changes(z):
    return sum(a != b for a, b in zip(z, z[1:]))
def replicate():
    p = rng.betavariate(5, 5)
    return [rng.random() < p for _ in y]
print(sum(changes(replicate()) >= changes(y) for _ in range(100_000)) / 100_000)
```

Only the two perfectly alternating sequences qualify. Each has conditional probability $p^4(1-p)^4$, so the exact [posterior predictive tail area](../../blueprint/roadmap/Probability/bayesian-statistics/posterior-predictive-tail-area.md) is $2B(9,9)/B(5,5)=14/2431$, about $0.006$; $B$ is the beta integral. A count-only check cannot distinguish `10101010` from `11110000`. The small tail area flags alternation that this model rarely reproduces. If seeing the sequence suggested counting changes, treat the check as exploratory. It does not identify a cause, give the probability the model is wrong, or validate any replacement. If alternation is plausible instrument behavior, model successive reads and check fresh sequences. The capstone's $10/21$ was a forecast; **this** calculation compares a replicated discrepancy with its observed value. For the opposite pattern, see [Gelman et al., §6.3, pp. 147–148, Figure 6.5](https://users.aalto.fi/~ave/BDA3.pdf#page=157): their sequence switches unusually *seldom*, so they examine the lower tail.

## 5. Predict data that did not enter the fit

Reserve two future reads **before** choosing or fitting the model. Fit to the first four only, publish the predictive distribution, then uncover the pair. If it is `10`, its ordered-pair probability under the capstone fit was $(4/6)(2/7)=4/21$. The $2/7$ is the forecast's conditional probability of a failure after a first success. Neither held-out read entered the fit. Score the frozen joint forecast, for example by its log probability $\log(4/21)$; compare forecasts on the same held-out units. One pair is little evidence about long-run predictive accuracy. For time-ordered deployment, train on earlier observations rather than randomly revealing later ones. See [*Stan User's Guide*, “Held-Out Evaluation and Cross-Validation”](https://mc-stan.org/docs/stan-users-guide/cross-validation.html).

Keep the three questions separate: **prior predictive** asks what data were plausible before fitting; **posterior predictive** asks what data the fitted model generates, including hypothetical repeats; **held-out evaluation** compares a training-only forecast with real observations set aside. A replicate is simulated, not an independent test set.

## 6. Refit under a different prior; share information only when warranted

Keep the capstone observations and the forecast event fixed. If rates near one-half were more plausible beforehand, try $\mathrm{Beta}(2,2)$. Its mean is still one-half, but its prior chance of four successes is $1/7$ instead of $1/5$. Three successes and one failure now give $\mathrm{Beta}(5,3)$; the two-success forecast is $(5/8)(6/9)=5/12$ rather than $10/21$. Report both if both priors are defensible. This sensitivity calculation tests dependence on the prior, **not** the constant-rate assumption. See Aalto's [“Prior sensitivity analysis”](https://avehtari.github.io/BDA_course_Aalto/assignments/assignment2.html#prior-sensitivity-analysis).

**Partial pooling: two testers, not one.** Tester A succeeds on its first read; tester B fails on its first. Suppose the testers were exchangeable before observing them. For a small model we can sum by hand, give their population mean $m$ equal prior chances of $1/4$ and $3/4$. Given $m$, draw independent tester rates $p_j\sim\mathrm{Beta}(4m,4(1-m))$; reads are independent conditional on their tester rates. Given $m$, the likelihood of this pair is $m(1-m)$, equal at the two possible means, so their posterior weights remain one-half. A's next-read chance is the average of $(4m+1)/5$ over these weights, $3/5$. B's is the average of $4m/5$, or $2/5$.

Where did sharing enter? With **A's success alone**, the higher mean would have posterior weight $3/4$, giving A a forecast of $7/10$. B's failure changes A's forecast despite adding no observation to A. Giving each tester its **own independent** copy of the same marginal prior would leave A at $7/10$; giving them **one common** rate with that marginal prior would yield the same forecast, $1/2$, for both. Partial pooling does neither. See Gelman et al., [§§5.2–5.3, exchangeability and conjugate hierarchical models](https://users.aalto.fi/~ave/BDA3.pdf#page=114), and [“Model 3: Partial Pooling (Chance of Success)”](https://mc-stan.org/learn-stan/case-studies/pool-binary-trials.html#model-3-partial-pooling-chance-of-success).

**What the route establishes.** The linked conjugacy and single-trial prediction theorems are proved in Lean. The [general posterior predictive law](../../blueprint/roadmap/Probability/bayesian-statistics/posterior-predictive-distribution.md) and the [posterior predictive tail area](../../blueprint/roadmap/Probability/bayesian-statistics/posterior-predictive-tail-area.md) are planned Blueprint articles. The numerical examples are hand derivations conditional on the stated models, not new Lean results. Whether a model predicts a particular tester well needs data. A posterior neither establishes that the likelihood identifies a parameter nor tells us what an intervention would do; choosing an action additionally requires a loss or utility.
