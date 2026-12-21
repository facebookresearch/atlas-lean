# Undergraduate biostatistics: from a health question to an estimate

Four people enter a study. Two have a recorded event and two leave follow-up without one. Does that mean half are event-free past day 3? To answer, first ask who entered the denominator, what counted as an event, and how long each person could have an event recorded.

**Reading order.** Bring fractions, conditional probability, variance, and the logarithm. Work through Part I before Part II: the outcome designed in the first exercise becomes the response in the regression and the event in the capstone. All counts and records below are synthetic.

**Why this level?** UNC–Chapel Hill’s [Biostatistics B.S.P.H., “Student Learning Outcomes”](https://catalog.unc.edu/undergraduate/programs-study/biostatistics-major-bsph/) connects research questions, descriptive and inferential analyses, random variation, and interpretation for different audiences. This route practices those skills; it is not a substitute for the degree. Penn State’s [STAT 509 §11.5, worked survival analysis](https://online.stat.psu.edu/stat509/lesson/11/11.5) supplies the capstone method, not a claim that survival theory is required of every undergraduate.

## I. Design the study before counting events

### 1. Who is studied, and what will be observed?

Two workplaces ask: *Among eligible workers who start a shift schedule, what proportion report a first headache that interrupts a usual activity within 28 days?* Start with the [population contract](https://github.com/facebookresearch/atlas-lean/blob/61d6c8919b2ccb3a1c62ac410a48204d4b209b40/docs/teaching/populations-undergraduate.md#1-population-contract). An estimand is the quantity we want, not the number we happen to record. A person is the study unit; their 28 daily forms are not 28 people.

**Design exercise, before looking at counts.** Write down eligibility, day zero, the event rule, the window, the numerator and the denominator. How would you handle two reports from the same person, a report on day 29, and an unanswered form? How would the interpretation change if the schedules were randomly assigned rather than simply recorded?

**One defensible protocol.** Enroll consenting workers free of an ongoing qualifying headache at the start of their schedule. Count the first new episode that the worker reports as interrupting a usual activity during days 1–28. Count that person once, even after a second episode; day 29 is too late. The denominator is all eligible entrants in the group, not completed forms or only those returning on day 28. An unanswered form leaves status unresolved if no other information settles it. Keep that person in the target; do not silently count them as event-free. If the intended outcome were *any physiological headache*, these reports would measure a different endpoint.

In the examples the investigators **observe** the usual schedule; workers on different schedules may differ at entry. In a randomized version, chance assigns the schedule to the person. That changes the basis of an assignment-group comparison, not who volunteered or whose outcome was recorded. Random assignment is not random sampling. For design, read [*Introduction to Modern Statistics*, 2e, ch. 2, “Sampling principles and strategies” and “Experiments”](https://openintro-ims.netlify.app/data-design.html), and [STAT 507, “Rationale & Design” of cohort studies](https://online.stat.psu.edu/stat507/Lesson06).

### 2. A binomial risk and its uncertainty

- **Estimand:** the probability $p$ of the specified first event by day 28 for a worker in the target group.
- **Observation:** suppose the status of each of $n>0$ entrants is known through day 28 or until their first event. The aggregate is $x$ people with the event out of $n$. This is a risk over a fixed period, not an incidence rate per person-day.
- **Estimator:** $\hat p=x/n$. For 20 events among 100 entrants, the estimate is 0.20. Under the binomial model the variance of $X$ is $np(1-p)$, so the sampling standard deviation of $X/n$ is $\sqrt{p(1-p)/n}$. Substituting 0.20 for $p$ gives an estimated standard error of 0.04, or **4 percentage points**, not four additional events known to be missing.
- **Empirical assumptions:** a fixed group size and independent Bernoulli outcomes with the same probability justify the binomial calculation. Shared workplace conditions can induce dependence. Complete ascertainment and a defensible connection between the enrolled and target populations matter for interpretation. A small standard error cannot repair selective enrollment or missed events.

Read the [binomial variance article](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/binomial-distribution/variance-of-has-law-binomial.md) and [*Introduction to Modern Statistics*, ch. 16, “Mathematical model for a proportion,” especially “Conditions”](https://openintro-ims.netlify.app/inference-one-prop). **Check:** if the same proportion came from 80 of 400 independent people, what would halve, and what source of error would remain?

## II. Compare outcomes, then allow incomplete follow-up

### 3. Risk, odds, and a regression coefficient

Keep Part I’s first-event definition, time origin and 28-day window. The usual day schedule has 20 events among 100; the usual evening schedule has 40 among 100. Outcomes are completely ascertained here. Specify the order **evening versus day** before calculating.

| | Comparing two groups | Interpreting logistic regression |
|---|---|---|
| **Estimand** | For group risks $p_E,p_D$, the risk difference $p_E-p_D$ and risk ratio $p_E/p_D$ (if $p_D>0$). | For interior probabilities, odds are $p/(1-p)$. With evening indicator $x$ and baseline covariate $z$, let $\log[p(x,z)/(1-p(x,z))]=\alpha+\beta x+\gamma z$. At the same $z$, the evening-to-day odds ratio is $e^\beta$. |
| **Observation** | For each schedule, count people with the endpoint and all eligible entrants. | Use event and total counts for each observed predictor pattern. Schedule totals alone cannot fit an adjustment for an unrecorded $z$. |
| **Estimator** | Substitute the two sample risks: $0.40-0.20=0.20$ (**20 percentage points**) and $0.40/0.20=2$. | Estimate $\beta$ by maximizing the binomial likelihood using counts by both schedule and $z$. Here we have only schedule totals. A **schedule-only** fit targets a different coefficient $b$: its fitted odds ratio is $e^{\hat b}=(40/60)/(20/80)=8/3$. This is neither the risk ratio of 2 nor an estimate adjusted for $z$. |
| **Empirical assumptions** | Independent people within and across groups, comparable eligibility, identical ascertainment and follow-up, and a sample relevant to the target groups. | Independent outcomes given the predictors; the stated log-odds form must be reasonable over the compared values. Interpreting one common conditional odds ratio assumes no schedule-by-$z$ interaction on that scale and data supporting comparison at that $z$. |

**Report in context:** “In these synthetic groups, 40% of evening workers and 20% of day workers reported the endpoint by day 28.” Neither that comparison nor an adjusted regression coefficient says that changing a worker’s schedule would change their risk. [Causal identification](causal-identification/README.md) is a separate question. For the measures see [STAT 507, lesson 4, ratio and difference calculations](https://online.stat.psu.edu/stat507/Lesson04); for the conditional model and likelihood see [STAT 501 §13.2, “Logistic Regression”](https://online.stat.psu.edu/stat501/lesson/13/13.2).

### 4. Capstone: whose day-3 status is known?

Use the same first-event definition, now in a separate cohort of **four independent entrants** followed from time zero. There are no ties, delayed entries or competing events. Times below are elapsed days. Read [fixed-horizon event status](fixed-horizon-event-status.md) first, then use the [Kaplan–Meier guide](../../../../Probability/nonparametric-survival/censored-data-and-the-kaplan-meier-estimator/kaplan-meier-estimator/README.md) for the estimator, not a second derivation of its theory.

- **Estimand:** $S(3)=P(T>3)$, the target population probability of remaining free of the first event **past** day 3. An event on day 3 counts against survival at 3.
- **Observation:** record $U=\min(T,C)$ and whether the event was observed, where $C$ is the end of follow-up. Label the synthetic records W = (1, event), X = (2, right-censored), Y = (3, event), Z = (4, right-censored). Before each recorded time, remove only people whose follow-up ended *earlier*.
- **Estimator:** start at 1. At each event multiply by the fraction of those just at risk who did not experience the event there. A censoring removes someone from subsequent risk sets; it does not make the curve drop.

| Day | At risk just before | What happens | Factor | Estimate just after |
|---:|---|---|---:|---:|
| 1 | W, X, Y, Z (4) | W has the event | $3/4$ | $3/4$ |
| 2 | X, Y, Z (3) | X is censored | $1$ | $3/4$ |
| 3 | Y, Z (2) | Y has the event | $1/2$ | $3/8$ |
| 4 | Z (1) | Z is censored | $1$ | $3/8$ |

Thus $\widehat S(3)=(3/4)(1/2)=3/8$. The crude fraction **without a recorded event** is $2/4=1/2$ (X and Z). It describes these records, not survival: Z was observed event-free past day 3, but X was last seen at day 2. X could have an unrecorded event at day 2.5 or remain event-free past day 3, with identical observed records. The actual fraction of these four event-free past day 3 could therefore be $1/4$ or $2/4$; $3/8$ estimates a population probability, not a fractional person.

- **Empirical assumptions:** for this unadjusted curve, a sufficient assumption is independence of latent event and censoring times within the target cohort, with a positive chance of remaining observable through the times of interest. Among those still event-free, losing observation should not select people with different subsequent event risk. Independence *across people* does not imply this *within-person* assumption. If people stop reporting because an episode is imminent, the arithmetic stays $3/8$ but its population interpretation is not justified by these four records. See [STAT 509 §5.2, “Special Considerations for Event Times”](https://online.stat.psu.edu/stat509/lesson/5/5.2) and [§11.5, risk sets and product factors](https://online.stat.psu.edu/stat509/lesson/11/11.5).

**Exit question.** If instead all four first-event times were observed without censoring and exactly two events occurred by day 3, both the empirical event-free fraction and the product-limit estimate at 3 would be $1/2$. Explain why changing the observation process, rather than merely relabeling the two censored records, makes this comparison legitimate.

## What the mathematics establishes

The binomial variance result starts with a binomial law. The [no-censoring reduction](../../../../Probability/nonparametric-survival/censored-data-and-the-kaplan-meier-estimator/kaplan-meier-estimator/km-survival-of-censored-eq-zero.md) starts with a nonempty sample and no censoring anywhere. The first result explains a standard error; the second explains why a headcount works when all event times are observed. Neither verifies that a reporting protocol captures the intended outcome, that these workers represent a population, or that censoring is independent.
