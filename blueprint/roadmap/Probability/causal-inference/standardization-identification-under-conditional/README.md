# Standardization: identification under conditional exchangeability

What would change if **everyone** in a course received one private assignment reminder on Monday, rather than **no one** receiving it? The outcome is completion by Friday. The estimand is the difference in those two completion probabilities in the same target population. Our proposed causal model lets prior completion history affect both who receives a reminder and who finishes.

## 1. Specify the intervention before predicting the outcome

Let $X$ record whether a student completed the previous assignment (0 for no, 1 for yes), $T$ indicate reminder assignment (1 for reminder, 0 for none), and $Y$ indicate completion by Friday. Write $Y(t)$ for the outcome under assignment $t$. We compare two policies, not two people: the target is

$$
\Delta=P(Y(1)=1)-P(Y(0)=1)=E[Y(1)-Y(0)].
$$

The [observed outcome from potential outcomes](../../nonparametric-survival/potential-outcomes-and-causal-identification/observed.md) supplies just one of those outcomes per person. A predictor of $Y$ given $T=1$ answers “Who finishes among those actually reminded?” It can predict well without answering what happens if the course changes its reminder policy. Even the [same observational law can arise from models with different intervention laws](../../../ComputerScience/machine-learning/causal-inference/causal-witnesses-observational-equivalence-and-s/equal-joint-interventions-differ.md).

**Prerequisites and reading order.** This upper-division methods route assumes conditional probability, weighted averages and an introductory course in study design or statistical inference. Read the model and assumptions below, compute both contrasts before interpreting them, then repeat the argument with a missing treatment arm. The [Harvard course outline](https://hsph.harvard.edu/wp-content/uploads/2025/01/FCA_Course_Outline_Online_2025_PDF.pdf) motivates the choice of a point intervention, baseline confounding and standardization (course description and modules 1–3). CMU's [36-467 syllabus](https://www.stat.cmu.edu/~cshalizi/dst/20/) identifies its undergraduate section; [lecture 27, “Causal vs. Ordinary Prediction” and “Expressing Causality in DAGs”](https://www.stat.cmu.edu/~cshalizi/dst/20/lectures/27/lecture-27.Rmd) distinguishes predicting an observed outcome from predicting the result of an intervention.

## 2. Decide what to adjust for

In the proposed directed acyclic graph (DAG), the arrows are $X\to T$, $X\to Y$ and $T\to Y$. The arrows describe possible causal mechanisms, not correlations fitted to the counts. Here $X$ is a **confounder**: $T\leftarrow X\to Y$ is an open noncausal path. Conditioning on $X$ blocks that path. Under $\operatorname{do}(T=t)$ the usual assignment rule is replaced, so the arrow into $T$ is cut; the distribution of pre-treatment $X$ does not change. Within each group we can then use the corresponding observed arm's risk and average over the **target** group shares.

Compare a **collider**: suppose a follow-up flag $C$ is set from both the assignment and the outcome, $T\to C\leftarrow Y$. This path is blocked when left alone. Selecting only flagged records can open it; the flag's ability to predict completion is not a reason to adjust for it. In the [two-coin collider example](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/canonical-junctions-chain-fork-and-collider/berkson-net-not-cond-indep-given-collide.md), the flag is on if either independent fair coin is heads. Among flagged pairs, seeing the first coin tails makes the second **certainly** heads, not just more likely. A variable's role is determined by the path and causal question, not by how predictive it is.

### What warrants the causal reading?

- **Consistency:** for someone assigned $T=t$, $Y=Y(t)$. Specify the same reminder, timing, outcome and deadline under both the hypothetical policy and observation. Assume one person's assignment does not affect another's outcome. A group label or a fitted regression does not ensure these conditions.
- **Conditional exchangeability:** for each $t$, $Y(t)\perp T\mid X$. At a given $X$, assignment must not select on the potential outcome. Random assignment within each group can supply this by design. With observational assignment, the proposed graph assumes that $X$ blocks all back-door paths: e.g., no unmeasured motivation that independently affects both assignment and completion. The table cannot verify this. The [finite structural-model back-door result](../../../ComputerScience/machine-learning/probabilistic-graphical-models/structural-causal-models-and-counterfactuals/measure-real-counterfactual-eq-backdoor.md) makes the link to interventions explicit under independent disturbances and overlap.
- **Positivity (overlap):** if $P(X=x)>0$, both assignments must be possible: $0<P(T=1\mid X=x)<1$. The assignment rule determines structural support; counts show where comparisons were actually observed. A small sample can leave a possible cell empty. Below, the limiting case deliberately changes the rule, not just the sample size.

For a fixed arm, expand $P(Y(t)=1)$ over $X$; exchangeability lets us condition on $T=t$ within each group, positivity makes that comparison available, and consistency replaces $Y(t)$ with $Y$. Subtracting arms gives

$$
\Delta=\sum_x P(X=x)\{P(Y=1\mid T=1,X=x)-P(Y=1\mid T=0,X=x)\}.
$$

This is **identification**: under the assumptions the observed *distribution* determines the intervention contrast. **Estimation** substitutes data for unknown probabilities, for instance by using the group proportions below. More observations can reduce sampling error; they cannot justify the graph or supply an arm forbidden by design. The ATE theorem below applies the [strong ignorability definition](../../nonparametric-survival/potential-outcomes-and-causal-identification/strongly-ignorable.md) to the pair $(Y(0),Y(1))$. Each arm-specific argument only needs independence of its own potential outcome and $T$ given $X$.

## 3. Worked capstone: why does the sign reverse?

These are **synthetic aggregate observations**, not student records. Treat the relative frequencies as an exact example law for the calculation. With a sample from an unknown law the same arithmetic is a plug-in estimate.

| Pre-treatment group | Assignment | Completed | Did not complete | Group and arm total | Completion risk |
|---|---|---:|---:|---:|---:|
| 0 | Reminder | 24 | 56 | 80 | 0.30 |
| 0 | No reminder | 4 | 16 | 20 | 0.20 |
| 1 | Reminder | 16 | 4 | 20 | 0.80 |
| 1 | No reminder | 56 | 24 | 80 | 0.70 |

First pool within assignment: 40 of the 100 reminded students finish; 60 of the 100 unreminded students finish. The **crude risk difference** (reminder minus no reminder) is $0.40-0.60=-0.20$. Why does neither within-group difference have that sign? Group 0 has lower completion in both arms and makes up $80/100$ of the reminded arm but only $20/100$ of the unreminded arm.

Now keep the population fixed. Both groups have 100 of the 200 students. Equivalently, equal assignment prevalence gives $P(X=0)=(0.8+0.2)/2=0.5$. Applying these same weights to each arm gives

$$
R_1=(0.30+0.80)/2=0.55,\qquad R_0=(0.20+0.70)/2=0.45.
$$

The **standardized risk difference** is $0.55-0.45=+0.10$, or 10 percentage points. The sign reversal is arithmetic. It is not evidence that the reminder helps: $+0.10$ equals the intervention contrast **if** the specified causal model, consistency and overlap are credible for this population. No effect of being in group 1 rather than group 0 is being estimated.

## 4. Remove overlap: which number disappears?

Keep both groups at 100, and leave group 0 unchanged. In a **different assignment policy**, no one in group 1 can receive a reminder. Its only observed arm now has 70 completions and 30 noncompletions without a reminder. The target weights are still halves; equal overall assignment prevalence is not retained or needed. The group-1 reminded risk has denominator zero: it is **missing, not zero**.

Let $q=P(Y(1)=1\mid X=1)$. Keep consistency and exchangeability on supported comparisons. The no-reminder target risk remains $0.45$. The reminder target risk would be $(0.30+q)/2$, so $\Delta=q/2-0.30$. Two causal models can agree on *every* observed count: in group 1 let everyone fail under a reminder ($q=0$), or let everyone finish ($q=1$), leaving their no-reminder outcomes and the assignment rule unchanged. The two full-population effects are $-0.30$ and $+0.20$. Thus even the sign is no longer determined. The group-0 contrast $0.30-0.20=0.10$ is still supported under the stated assumptions, but answers a **different target-population question**. Borrowing group 0's effect for group 1 would add an extrapolation assumption.

## From the example to a general result

- [Supported risk sum and missing arm mass](supported-risk-sum-and-missing-arm-mass.md)
- [Sharp risk differences without full overlap](sharp-risk-differences-without-overlap.md)

The first page gives the finite-table calculation; the second characterizes exactly which effects are compatible with the observed table under consistency and conditional exchangeability. With full overlap the interval collapses to the ordinary standardized difference. In the modified example the width is one half because the stratum missing an arm has half the target population's mass.

## Sources and further reading

- Hernán and Robins, [*Causal Inference: What If*, January 2, 2025 edition](https://miguelhernan.org/s/hernanrobins_WhatIf_2jan25.pdf): [§§1.1–1.3](https://miguelhernan.org/s/hernanrobins_WhatIf_2jan25.pdf#page=12) define potential outcomes and causal contrasts; [§2.3](https://miguelhernan.org/s/hernanrobins_WhatIf_2jan25.pdf#page=28) derives standardization. [§§3.1–3.5](https://miguelhernan.org/s/hernanrobins_WhatIf_2jan25.pdf#page=36) distinguish the three identification conditions; [§6.3](https://miguelhernan.org/s/hernanrobins_WhatIf_2jan25.pdf#page=85) treats colliders, [§7.3](https://miguelhernan.org/s/hernanrobins_WhatIf_2jan25.pdf#page=98) the back-door criterion, and [§10.1](https://miguelhernan.org/s/hernanrobins_WhatIf_2jan25.pdf#page=140) identification versus estimation.
- Ding, [*A First Course in Causal Inference*, public lecture-note version, Chapter 10](https://arxiv.org/html/2305.18793v1), Definition 10.1 and Theorem 10.1, especially equations (46)–(47): the standardized and crude comparisons use different covariate distributions. The counts above illustrate the formulas; they are not data from either source.
- Compare the [general back-door adjustment article](../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/causal-inference-and-biostatistics/causal-identification/back-door-adjustment.md) with the finite structural-model result above. A mathematical implication with explicit hypotheses does not establish that those hypotheses hold in a study.

## Standardization results

- [Integral cond eq inv mul](integral-cond-eq-inv-mul.md)
- [Integral eq sum preimage](integral-eq-sum-preimage.md)
- [Per cell treated](per-cell-treated.md)
- [Per cell control](per-cell-control.md)
- [Standardization, control arm](integral-eq-sum-standardized-control.md)
- [Standardization, treated arm](integral-eq-sum-standardized-treated.md)
- [Identification of the ATE by standardization](integral-sub-eq-sum-standardized.md)
