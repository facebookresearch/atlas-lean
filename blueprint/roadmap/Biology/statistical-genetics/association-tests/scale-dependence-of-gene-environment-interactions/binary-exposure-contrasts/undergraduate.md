# Genes and Environment: reading four risks

Two groups can have the same exposure risk ratio and different exposure risk differences. The way to see why is to keep the four denominators visible. Nothing in this course estimates anyone's susceptibility.

## Before you start

Bring introductory genetics and epidemiology, conditional probability, fractions and algebra. A recorded marker is a **label**, not a mechanism or an intervention. By the end you should be able to specify a comparison before calculating it, report a difference and a ratio with their units, and say which missing observations a calculation would require. Read units 1–4 in order.

[Harvard DBMI](https://dbmi.hms.harvard.edu/research-areas/genes-environment) names the research area, not a syllabus or a source for the mathematics. The [UC Irvine PUBHLTH 163 course description](https://sites.uci.edu/e3lab/teaching/) motivates exposure and susceptibility measurement. [Southern Utah University's BIOL 3340 syllabus](https://my.suu.edu/syllabus/202530/BIOL-3340-01/) places disease frequency and association before bias, confounding and effect modification (schedule entries 4–5 and 9–10).

## 1. Decide what goes into a cell

**Question.** What is the denominator of “60 percent”? Imagine a study of an ordinary morning daylight window and whether a diary entry is completed by Friday. Fix one eligible population, one baseline, one rule for the preceding week's exposure ($E=1$ if the recorded weekly average clears a prespecified cutoff, $0$ otherwise), one Friday deadline and one rule for recording completion ($Y=1$). A baseline marker is recorded as $G=0$ or $1$. All data below are invented aggregate counts; the endpoint need not be a disease.

For each $(g,e)$ let $n_{ge}$ count eligible observations and $y_{ge}$ count completions. With complete ascertainment, $n_{ge}>0$ and $0\le y_{ge}\le n_{ge}$, the empirical [stratum risk](../../../../epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/odds-ratio-collapsibility/stratum-risk.md) is $r_{ge}=y_{ge}/n_{ge}$. Dividing by all four cells instead would give a *joint fraction*, not the risk within that cell. In the last row below, $60/100$ and $60/400$ answer those two different questions. If Friday passes without follow-up, “unknown” is not automatically “no”; compare the [fixed-horizon endpoint](../../../../epidemiology/sensitivity-specificity-and-predictive-values/causal-inference-and-biostatistics/fixed-horizon-event-status.md).

## 2. Compare within a marker group, not across denominators

Hold $G=g$ fixed. The reference is the $E=0$ cell. The risk difference $d_g=r_{g1}-r_{g0}$ is an absolute change in probability; the risk ratio $k_g=r_{g1}/r_{g0}$ is unitless and needs $r_{g0}>0$. If both strata have a common ratio $k$, substitution gives $d_g=(k-1)r_{g0}$. A larger baseline risk can therefore yield a larger absolute difference without a larger ratio. With baseline risk zero, a difference still exists, but a ratio to that baseline does not.

**Worked capstone.** First read the indices as **(marker, exposure)**. Each denominator is 100. Reconstruct the risks before reading the answer.

| $G$ | $E$ | Completed | Did not complete | Eligible | Observed risk |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 10 | 90 | 100 | 0.10 |
| 1 | 0 | 20 | 80 | 100 | 0.20 |
| 0 | 1 | 30 | 70 | 100 | 0.30 |
| 1 | 1 | 60 | 40 | 100 | 0.60 |

The exposure differences are $0.30-0.10=0.20$ and $0.60-0.20=0.40$. The [additive interaction](four-cell-additive-contrast.md) is $0.60-0.20-0.30+0.10=1/5$, or 20 percentage points. Both risk ratios are 3. Their ratio, the [multiplicative interaction](../../../../epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/case-only-interaction/risk-ratio-interaction.md), is $(0.60\cdot0.10)/(0.20\cdot0.30)=1$. “No interaction” without a scale would misreport this table. The counts determine these descriptive contrasts exactly; if sampled, the contrasts estimate unknown population quantities with sampling uncertainty.

## 3. Separate heterogeneity from confounding

Prerequisite: compare the two within-group differences in unit 2. **Modification on a scale** asks whether a contrast differs by group on that scale. **Confounding** asks whether the observed exposure contrast mixes in causes of both exposure and outcome, so it does not identify the contrast under an exposure intervention. Counting heterogeneity neither diagnoses nor removes confounding.

**Exercise.** Suppose an earlier scheduling variable has two levels with completion risks $1/5$ and $4/5$ under either exposure. If the higher-risk level makes up $3/4$ of the exposed arm and $1/4$ of the unexposed arm, the crude risks are $13/20$ and $7/20$. Each within-schedule difference is zero. The crude difference of $3/10$ arose from mixing different groups. A causal explanation needs a study design or assumptions about the common cause, not just those two averages. Conversely, standardizing both arms to the same mix does not make unequal within-group differences equal. See Hernán and Robins, [§§4.1–4.4 and 7.1–7.2](https://miguelhernan.org/s/hernanrobins_WhatIf_2jan25.pdf).

## 4. Change the observation rule

Prerequisite: the denominator and horizon from unit 1. Recording one sunny morning instead of a weekly average can move observations between $E$ columns with no change in their completion status. The new columns need not estimate the old weekly contrast. A missing *outcome* is a different problem: its observation already belongs to a cell, but its contribution to the numerator is unknown.

**Remove complete ascertainment.** Replace the $(1,1)$ row by 48 yes, 32 no and 20 unknown, still out of 100. The complete-case risk is $48/80=0.60$. If $u$ of the missing entries are yes, $u$ can be any integer from 0 to 20. The full-cell risk is $(48+u)/100$; both $0.48$ and $0.68$ fit exactly the same report. With the other cells unchanged the additive interaction ranges from $0.08$ to $0.28$ in steps of $0.01$. The [worst-case bounds for a mean with missing outcomes](../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/worst-case-bounds-for-a-mean-with-missing-outcomes.md) use the same endpoint logic for bounded real outcomes. Here the counts are integers: counting known cases plus unknown cases proves the bounds; treating the middle value as identified does not. For reporting cell counts and contrasts, see Knol and VanderWeele (2012), [effect-modification recommendations, steps 1–4 and Table 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC3324457/).

**Frontier exercise (empirical).** Would one morning's label recover the weekly category equally often in both marker groups? This is a study question motivated by Keogh et al. (2020), [STRATOS Part 1, §§2.2 and 4](https://shawstat.org/wp-content/uploads/2021/03/STRATOS-ME-GuideancePart1-SIM2020.pdf), not an open theorem or a reported difference. A representative validation sample reporting aggregate cross-tabulations of both labels by group against the same weekly reference could answer it, with uncertainty. The completion table cannot.

**Exit ticket → [graduate course](graduate.md).** Hand over the four ordered risks, both stratum differences, the two scale-specific answers, and one observation rule that could invalidate them. Add regression, study design and conditional expectation before taking the next route. Neither four risks nor a fitted interaction establish a causal mechanism or predict an individual's response.
