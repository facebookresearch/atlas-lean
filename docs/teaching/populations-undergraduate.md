# Measuring and comparing populations: an undergraduate route

Start with **which population, which unit, which time window, which quantity, and which denominator**. This six-unit route connects quantitative social-science methods to demography and public health through those questions. It is a syllabus-to-results guide, following the [undergraduate physics crosswalk](physics-undergraduate.md), not a new general statistics course, a paper survey, a clinical guide, or a proof assignment.

The [capstone](#capstone-equal-age-specific-rates-different-crude-rates) uses synthetic aggregate counts only. Its mathematics already exists in the [life-table and direct-standardization roadmap](../../blueprint/roadmap/Biology/population-dynamics/life-tables-and-direct-standardization/README.md). Reading order below is **teaching navigation**, not a new statement or proof-dependency graph. No result pages or Lean declarations are added.

## Two independent course anchors

These are dated public syllabi, not claims about today's offerings or a universal undergraduate curriculum.

| Program and public syllabus | Scope actually supported by the syllabus | What this route borrows; what it leaves out |
|---|---|---|
| **MIT 17.871, Political Science Laboratory, Spring 2012**: [syllabus](https://ocw.mit.edu/courses/17-871-political-science-laboratory-spring-2012/pages/syllabus/), [assigned readings](https://ocw.mit.edu/courses/17-871-political-science-laboratory-spring-2012/pages/readings/) | The syllabus explicitly addresses undergraduate political scientists, combining intuitive statistics, research mechanics, and an individual project. Reading sessions 3 and 5 cover descriptive statistics; 13–14 cover sampling and inference. Session 14 recommends Freedman, Pisani and Purves, *Statistics*, 3rd ed., Chapters 20–21, 23–24, including measurement error. | Borrow the question-to-data-to-written-argument workflow, sampling, and comparison of distributions. Regression and hypothesis testing occupy substantial course time but are not prerequisites for this route's arithmetic capstone. |
| **UC Berkeley Demography 110, Fall 2017**: [joint 110/210 syllabus](https://www.demog.berkeley.edu/wp-content/uploads/2022/06/110_210_syllabus_2017.pdf) | The undergraduate 110 description requires only high-school algebra. The tentative schedule includes population balance, cohorts and periods, life tables, and Week VI age-standardized rates. The required text is Kenneth W. Wachter, *Essential Demographic Methods* (2014). The syllabus separately identifies 210 as the deeper graduate course. | Borrow explicit population accounting, exposure denominators, and age-standardized comparison. This is the **110** level, not 210; population projection, stable populations, fertility models, and full life-table construction remain outside the core route. |

The courses complement rather than duplicate one another: MIT supplies the empirical-research workflow; Berkeley makes population composition and time at risk explicit. The syllabi establish **scope**. The textbook and methods sections in [Sources](#sources-for-the-claims) establish the definitions and formulas used below; merely being on a reading list is not evidence for a mathematical claim.

## Reading status

Coverage was inspected against Atlas `main` commit `f37c4999761ad3c1d40385da74d26c16678352ab`, Lean `v4.36.0`, and pinned Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Status is a snapshot, not a claim that this guide proves anything.

- **Proved**: the named declaration has a proof in the inspected sources; its hypotheses still matter. A definition alone is not a proved empirical assertion.
- **Lean statement only**: a checked declaration states the result with deferred proof. No required outcome below relies on one.
- **Planned in prose**: the guide or an existing unlinked Blueprint page states the outcome, without claiming a Lean proof of it.
- **Verified gap**: the stated, bounded inspection found the missing piece. Here the gap filled is the cross-subject teaching route, not a new theorem.
- **Not yet checked**: no coverage or absence claim is made. This is the status of the optional advanced signposts.

## Syllabus-to-results crosswalk

For compact names below, `Sampling` means `MathlibExt.Probability.Sampling`, `Measurement` means `MathlibExt.Probability.Statistics.Measurement`, and `LifeTable` means `MathlibExt.Biology.Demography.LifeTable`. The last namespace is retained in a **Domains** module; the source path, not the namespace's spelling, identifies the library.

| Unit and assessable outcome | Existing result or teaching material | Status and limits |
|---|---|---|
| **1. Define the comparison.** Write a population/unit/window/quantity/denominator contract before calculating. | [Population contract](#1-population-contract); Statistics Canada, Ch. 2, pp. 11–12, and §7.2.1. | **Planned in prose.** Choosing a meaningful target is a study-design judgment, not something an algebraic identity validates. |
| **2. Explain inclusion weights.** Derive a design-unbiased total and, for known positive population size, a mean. | [Inclusion probability](../../blueprint/roadmap/Probability/statistical-estimation/finite-population-survey-sampling/inclusion-probability.md); [HT total](../../blueprint/roadmap/Probability/statistical-estimation/finite-population-survey-sampling/horvitz-thompson-total.md); [unbiased total](../../blueprint/roadmap/Probability/statistical-estimation/finite-population-survey-sampling/integral-horvitz-thompson-total.md) and [mean](../../blueprint/roadmap/Probability/statistical-estimation/finite-population-survey-sampling/integral-horvitz-thompson-total-div-card.md). Exact declarations: `Sampling.integral_horvitzThompsonTotal` and `Sampling.integral_horvitzThompsonTotal_div_card` in [HorvitzThompson.lean](../../MathlibExt/Probability/Sampling/HorvitzThompson.lean). | **Proved.** Finite population, a probability distribution on samples, fixed real responses, and positive inclusion probability for every unit. Use a nonempty population to interpret the mean. |
| **3a. Explain one reliability model.** Separate a score's predictable and residual variance. | [True-score/error variance decomposition](../../blueprint/roadmap/Probability/statistical-estimation/item-response-models/reliability-and-generalizability/variance-eq-variance-cond-exp-add-varian.md); exact `Measurement.variance_eq_variance_condExp_add_variance_sub_condExp` in [TrueScore.lean](../../MathlibExt/Probability/Statistics/Measurement/TrueScore.lean). | **Proved.** Probability measure, square-integrable score, and a chosen sub-sigma-algebra. This is a model-based variance identity, not proof that the score measures the intended construct. |
| **3b. Distinguish reliability from validity.** Give a consistent-but-wrong measurement example and say what evidence it lacks. | [Measurement discussion](#3-measurement-reliability-is-not-validity); Bhattacherjee, Ch. 7, “Reliability,” “Validity,” and “Theory of Measurement.” | **Planned in prose.** Construct interpretation and empirical validity are not certified by the variance decomposition. |
| **4. Distinguish a proportion from a rate.** Check inclusion of the numerator in a risk set and label units of exposure. | [Death probability](../../blueprint/roadmap/Biology/population-dynamics/life-tables-and-direct-standardization/death-probability.md), [its bounds](../../blueprint/roadmap/Biology/population-dynamics/life-tables-and-direct-standardization/death-probability-mem-icc.md), and [central death rate](../../blueprint/roadmap/Biology/population-dynamics/life-tables-and-direct-standardization/central-death-rate.md); `LifeTable.deathProbability_mem_Icc` in [LifeTable.lean](../../Domains/Biology/Demography/LifeTable.lean). | **Proved** for the bound with positive risk set and deaths between zero and the risk set. The operational distinction between people and person-time is **planned in prose**, supported by CDC Lesson 3 §2. |
| **5. Use stratification without confusing its purpose.** Combine stratum sample means using target-population shares, not the achieved sample shares. | Existing [variance of the stratified sample mean](../../blueprint/roadmap/Probability/statistical-estimation/bias-and-mean-squared-error-of-estimators/variance-of-the-stratified-mean-estimator.md), including unbiasedness. | **Planned in prose.** The page is marked not ready for formalization. Its design is independent simple random sampling without replacement within each stratum; its variance formula is not claimed proved here. |
| **6a. Explain the crude gap.** Derive a pooled rate as an exposure-weighted sum and isolate the composition term. | [Pooled exposure identity](../../blueprint/roadmap/Biology/population-dynamics/life-tables-and-direct-standardization/crude-rate-central-death-rate.md), [weighted sum](../../blueprint/roadmap/Biology/population-dynamics/life-tables-and-direct-standardization/crude-rate-eq-sum-population-share-mul.md), and [common-rate composition effect](../../blueprint/roadmap/Biology/population-dynamics/life-tables-and-direct-standardization/crude-rate-sub-crude-rate-of-same-rates.md). | **Proved.** Exact declarations are `LifeTable.crudeRate_centralDeathRate`, `LifeTable.crudeRate_eq_sum_populationShare_mul`, and `LifeTable.crudeRate_sub_crudeRate_of_same_rates`. The teaching interpretation uses positive exposures and nonnegative event counts. |
| **6b. Apply one common standard.** Compute both standardized rates and explain why their equality is not causal evidence. | Existing [direct-standardization identity](../../blueprint/roadmap/Biology/population-dynamics/life-tables-and-direct-standardization/directly-standardized-rate-eq-crude-rate.md), exact `LifeTable.directlyStandardizedRate_eq_crudeRate`; [capstone](#capstone-equal-age-specific-rates-different-crude-rates). | **Proved** algebra for the standardization identity; the numerical example and noncausal interpretation are **planned in prose** here. Equal rates under identical weights are the same weighted sum, not an additional theorem request. |

## Suggested teaching sequence

Allow two meetings per unit: one for definitions and a small calculation, one for explaining a comparison in writing. Prerequisites are fractions, finite sums, weighted averages, and a first introduction to probability and variance. The guide uses the advanced formal statements as references; conditional-expectation proofs, item-response fitting, regression, and causal identification are not prerequisites.

### 1. Population contract

Before seeing an answer, fill in:

1. **Target population and frame:** who is included, where, and what accessible frame could omit them?
2. **Unit:** person, household, event, or another unit? A household selection probability is not automatically a person's inclusion probability.
3. **Window:** reference date for a snapshot or start/end of observation for events. Match numerator and denominator to the same eligible population and period.
4. **Quantity of interest:** a count, a proportion at a date, a mean score, an incidence rate over a period, or a rate under a declared reference composition?
5. **Denominator and units:** eligible people, known population size, weighted estimated size, or accumulated person-years at risk? State missing-data and entry/exit conventions.

For the capstone: populations A and B are synthetic adult populations observed during the same one-year interval; the unit at risk is a person, and the numerator counts first incident events under one common event definition. Accumulate person-time only while eligible, event-free, and under observation, stopping at the first event, exit, or end of the window. The common attained-age strata are 18–64 and 65+; if someone crosses the cutoff, allocate exposure and events to the stratum at that time. No individual records are needed.

**Exercise:** explain why “20 events” and “20%” are incomplete or different claims, and why an equal number of observed people need not provide equal person-time. Sources: Statistics Canada Ch. 2 and CDC Lesson 3 §2.

### 2. Survey design and inclusion probabilities

Let a finite, nonempty target population be $U$, of known size $N$, with fixed values $y_i$. A sampling design assigns probabilities to subsets $s$ of $U$. Write $I_i$ for inclusion and $\pi_i=\Pr(I_i=1)>0$. The design weight is $d_i=1/\pi_i$, not a probability and not generally a weight summing to one. Then

$$
\widehat Y_{HT}=\sum_{i\in s}\frac{y_i}{\pi_i},
\qquad
\mathbb E_p[\widehat Y_{HT}]
=\sum_{i\in U}\frac{y_i}{\pi_i}\mathbb E_p[I_i]
=\sum_{i\in U}y_i.
$$

Dividing by fixed, known $N>0$ gives an unbiased population-mean estimator; using binary $y_i$ gives an estimator of a population proportion. An unequal-probability HT estimate need not itself lie in $[0,1]$, even though the population proportion does. This is the existing HT theorem and its known-$N$ corollary, not a new proof target.

Do **not** replace $N$ silently by $\widehat N=\sum_{i\in s}d_i$. The ratio mean $\sum d_i y_i/\sum d_i$ requires a nonempty realized sample, so the sum of its positive design weights is positive. Positive inclusion probability for every unit does not rule out an empty draw, on which this ratio is undefined; the known-$N$ HT estimator above remains defined. The ratio mean is a different estimator, and the expectation of a ratio is not generally the ratio of expectations. Statistics Canada's §7.2.1 uses the estimated-denominator form for an average. Its final weights can include adjustments; the exact unbiasedness argument above is for the stated sampling design and its inverse inclusion probabilities, not an automatic guarantee for every adjusted weight.

**Exercise:** a design includes one unit with probability $1/2$ and another with $1/4$. Explain their design weights 2 and 4. State why a frame omitting a target unit ($\pi_i=0$) cannot be repaired by this formula, and why design weights alone do not establish valid measurement or eliminate nonresponse bias. Source: Statistics Canada §7.1, pp. 119–120; §7.2.1, pp. 131–132.

### 3. Measurement: reliability is not validity

Reliability concerns consistency; validity concerns whether an interpretation represents the intended construct. An instrument that always adds five units can be repeatable yet miscalibrated for an absolute quantity. More generally, consistently recording the wrong construct does not become valid by repetition. See Bhattacherjee Ch. 7, not the syllabi alone.

The existing true-score model chooses $T=\mathbb E[X\mid\mathcal G]$ and $E=X-T$. For square-integrable $X$ on a probability space, the linked result gives $\operatorname{Var}(X)=\operatorname{Var}(T)+\operatorname{Var}(E)$. Choosing $\mathcal G$ is part of the model, not empirical validation of the construct. In pinned Mathlib, [`ProbabilityTheory.variance_add_const`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Moments/Variance.lean#L230) also shows why variance alone does not detect an additive offset.

A high coefficient alpha is not a validity certificate. The existing alpha/reliability equality in [TrueScore.lean](../../MathlibExt/Probability/Statistics/Measurement/TrueScore.lean) requires its tau-equivalent model and uncorrelated-error hypotheses. Likewise, `Measurement.totalScore_sufficient_rasch` in [ItemResponse.lean](../../MathlibExt/Probability/Statistics/Measurement/ItemResponse.lean#L259) concerns the locally independent Rasch model with fixed item difficulties. Its conclusion is statistical sufficiency **within that model**, not a claim about real-world construct validity or cross-population comparability. Item-response theory is a signpost, not a required new unit.

**Exercise:** give one piece of repeatability evidence and one piece of construct-validity evidence for a hypothetical survey score. Explain why neither inverse inclusion weights nor age adjustment repairs a change in the question's meaning.

### 4. Rates versus proportions

A proportion has a numerator contained in its denominator: for example, new cases among a fixed initially at-risk group divided by that group's size, with a specified period and adequate outcome follow-up. It is dimensionless and lies between zero and one. A person-time incidence rate divides new events by accumulated eligible time at risk and has units of inverse time. It is not bounded by one in the same way, and “per 1,000 person-years” is not “per 1,000 people.”

For an incident first event, stop counting a person's at-risk time at that event; also state how loss to follow-up and entry are handled. A rate cannot simply be read as a probability over a period. No constant-hazard assumption is needed for the pooled-rate arithmetic below; additional modeling assumptions would be needed to convert a rate into a risk. Source: CDC Lesson 3 §2, “Incidence proportion,” “More About Denominators,” and “Incidence rate or person-time rate.”

### 5. Stratification and four different weights

Stratification can be part of **sampling design** or part of **descriptive comparison**. They are not the same operation. If a population has stratum sizes $N_h$, draw a nonempty simple random sample without replacement of $n_h$ people in each stratum, independently across strata. Each unit in stratum $h$ has inclusion probability $n_h/N_h$. The estimator of the target mean combines stratum sample means with $N_h/N$, not $n_h/\sum_j n_j$; disproportionate sampling need not give a self-weighting sample. Reuse the existing [stratified-mean page](../../blueprint/roadmap/Probability/statistical-estimation/bias-and-mean-squared-error-of-estimators/variance-of-the-stratified-mean-estimator.md) rather than create it again.

| Weight | Denominator that generates it | Question it answers |
|---|---|---|
| Survey design weight $d_i=1/\pi_i$ | Unit's inclusion probability under the sampling design | How does a sampled unit represent the specified finite population? These weights need not sum to one. |
| Stratified survey share $N_h/\sum_jN_j$ | Known target-population number of people | How should stratum sample means be combined to estimate that population's mean? |
| Crude incidence-rate weight $E_{gh}/\sum_jE_{gj}$ | Population $g$'s **observed person-time** | What is that population's pooled rate under its actual exposure composition? |
| Direct age-standardization weight $w_h^*=S_h/\sum_jS_j$ | **Chosen standard** population counts $S_h$ | What rate index results if each population's age-specific rates receive the same reference weights? |

All normalized shares require a positive total. Each age-specific rate additionally requires positive person-time in its cell. A zero-exposure cell is not evidence of a zero rate. The code's totalized division conventions are not a study-design justification for filling such a cell with zero.

Survey weighting addresses selection into a sample; standardization addresses the reference composition of a comparison. One analysis may need both, but a 50/50 reference standard is not a sampling design and an inverse inclusion probability is not an age-standardization weight. Sources: Statistics Canada §7.1–7.2.1; NCI SEER “Rate Algorithms,” age-adjusted-rate paragraph and formula.

## Capstone: equal age-specific rates, different crude rates

Use the population contract above. Every number is synthetic. Counts are observed aggregate events, not fitted values or claims about an actual population.

| Population | Age stratum | Person-years $E_{gh}$ | Events $D_{gh}$ | Rate $1000D_{gh}/E_{gh}$ | Share of that population's person-time |
|---|---|---:|---:|---:|---:|
| A | Younger (18–64) | 3,000 | 6 | 2 | 3/4 |
| A | Older (65+) | 1,000 | 10 | 10 | 1/4 |
| B | Younger (18–64) | 1,000 | 2 | 2 | 1/4 |
| B | Older (65+) | 3,000 | 30 | 10 | 3/4 |

The two rates in each population are **2 and 10 events per 1,000 person-years**. Let $r_{gh}=1000D_{gh}/E_{gh}$, expressed on that scale, and $q_{gh}=E_{gh}/\sum_jE_{gj}$. Cancelling each positive cell exposure gives

$$
C_g=1000\frac{\sum_hD_{gh}}{\sum_hE_{gh}}
=\sum_h\frac{E_{gh}}{\sum_jE_{gj}}\left(1000\frac{D_{gh}}{E_{gh}}\right)
=\sum_hq_{gh}r_{gh}.
$$

Thus

$$
C_A=1000\frac{6+10}{3000+1000}
=\frac34(2)+\frac14(10)=4,
\qquad
C_B=1000\frac{2+30}{1000+3000}
=\frac14(2)+\frac34(10)=8.
$$

The **denominators generate the crude weights**: they are person-time shares, not event shares and not an assumed ratio of headcounts. Since the age-specific rates are common, the existing composition-effect identity gives

$$
C_B-C_A
=2\left(\frac14-\frac34\right)
+10\left(\frac34-\frac14\right)
=-1+5=4.
$$

Now declare a separate synthetic **standard population**, with reference counts $S_{\text{young}}=S_{\text{old}}=1000$. Its counts generate $w_h^*=S_h/(1000+1000)=1/2$. These reference counts are not either study's event counts or observed follow-up. Applying the same fixed weights to the rates preserves the units of events per 1,000 person-years:

$$
R_A^*=\tfrac12(2)+\tfrac12(10)=6,
\qquad
R_B^*=\tfrac12(2)+\tfrac12(10)=6.
$$

This follows NCI SEER's direct-adjustment formula: average age-specific rates with **the standard population's** normalized age counts. SEER describes population-based annual denominators; this exercise instead supplies person-years directly. The observed crude weights must therefore be derived from those exposures, not copied from a headcount distribution.

### Link to the existing result, not a new result

The exact capstone declaration is [`MathlibExt.Biology.Demography.LifeTable.crudeRate_sub_crudeRate_of_same_rates`](../../Domains/Biology/Demography/LifeTable.lean#L326), represented by [this canonical Blueprint article](../../blueprint/roadmap/Biology/population-dynamics/life-tables-and-direct-standardization/crude-rate-sub-crude-rate-of-same-rates.md). Set its sizes $N=(3000,1000)$ and $n=(1000,3000)$ to the person-times, and its common rates to $T=(2,10)$ on the per-1,000 scale. Its first conjunct is the displayed crude-gap calculation. **Its second conjunct uses two different standards, $n$ and $N$; it is not the equal-common-standard claim.**

For that latter calculation, reuse `MathlibExt.Biology.Demography.LifeTable.directlyStandardizedRate_eq_crudeRate` and `MathlibExt.Biology.Demography.LifeTable.crudeRate_eq_sum_populationShare_mul`, with the **same** $S=(1000,1000)$ and the same $T$ for both populations. Both expressions have identical arguments. No second theorem or duplicate Blueprint page is needed. The underlying pinned Mathlib [`Finset.centerMass`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Combination.lean#L45) already represents the normalized weighted sum.

### What the adjustment does not establish

The observed crude-rate gap is entirely a composition term **in this table**. The common-standard equality is a descriptive comparison, not evidence that a treatment, place, or population label causes or does not cause an outcome. No intervention, random assignment, counterfactual contrast, or causal-identification assumptions were supplied. Age adjustment also does not fix measurement differences, omitted variables, or residual age differences inside these broad strata. NCHS explicitly describes age-adjusted rates as relative indexes, not actual measures of risk.

A fair descriptive report therefore gives the age-specific rates, raw counts and exposures, common age boundaries, observation window, and chosen standard alongside the standardized index. “Fair” here means a transparent like-for-like descriptive comparison, not a theorem about social fairness. Choosing a different common standard can change the index's level: with younger weight $w$, both become $2w+10(1-w)=10-8w$. Equality persists here because the two rate vectors are identical, not because all standards always give the same number.

**Capstone submission:** reproduce 4, 8, and 6 from the counts and again from the weighted sums; label every denominator and unit; identify the exact existing declaration; then write a paragraph rejecting a causal interpretation. No individual-level data or clinical recommendations are needed.

## Assembly decisions and unresolved gaps

- **Verified gap, filled here:** a teaching route tying the inspected survey-sampling, measurement, and demographic articles to one explicit population-comparison exercise. The inspected `docs/teaching/` entries did not already supply this route.
- **Reuse, not new pages:** the finite-population sampling module, `ItemResponse.lean`, measurement/true-score modules, the life-table module and their annotation rows were inspected. Pinned Mathlib's weighted-sum and variance definitions provide generic foundations. This adds no result node, status annotation, card, or proof dependency.
- **Planned in prose, still unresolved:** the existing stratified-mean page includes a formalization-expansion item. Its proof is not completed by this guide. The separate [direct age-standardized incidence-rate page](../../blueprint/roadmap/Biology/epidemiology/burden-surveillance-and-intervention-effects/burden-of-disease-measures/direct-age-standardized-incidence-rate.md) includes Poisson unbiasedness and variance claims; those additional claims remain planned and are **not** required or claimed proved by the deterministic capstone.
- **Planned in prose:** study eligibility, construct validity, data-quality judgments, and why an observational reweighting is not a causal identification argument are teaching outcomes, not missing algebra to be disguised as new theorems.
- **Not yet checked, later signposts only:** causal transportability and measurement invariance across groups. Neither is required to complete this undergraduate route. Their broader library coverage was not audited here.

## Sources for the claims

1. **Survey scope and estimators:** Statistics Canada, *Survey Methods and Practices*, Catalogue 12-587-X (first published 2003, copyright 2010), [full methods manual](https://www150.statcan.gc.ca/n1/en/pub/12-587-x/12-587-x2003001-eng.pdf?st=ot1l6NEE). Ch. 2, pp. 11–12 (population, units, reference period); Ch. 7 §7.1, pp. 119–120 (inverse-probability design weights); §7.2.1, pp. 130–132 (types of estimates, totals, averages, proportions). Page numbers are printed pages. The known-$N$ unbiased mean above is explicitly derived from the total identity and is the linked Atlas corollary; it is not attributed to the manual's ratio-mean formula.
2. **Measurement:** Anol Bhattacherjee, *Social Science Research: Principles, Methods, and Practices*, 2nd ed. (2012), ISBN 978-1475146127, Ch. 7, “Scale Reliability and Validity,” especially “Reliability,” “Validity,” and “Theory of Measurement”; [chapter PDF hosted by the University of Oklahoma](https://www.ou.edu/limclass/5043/reading/mod11/validity_reliability.pdf). This is the conceptual source, not evidence that a particular survey instrument is valid.
3. **Denominators and units:** CDC, *Principles of Epidemiology in Public Health Practice*, [Lesson 3, Section 2: Morbidity Frequency Measures](https://archive.cdc.gov/www_cdc_gov/csels/dsepd/ss1978/lesson3/section2.html), Table 3.3, “Incidence proportion,” “More About Denominators,” and “Incidence rate or person-time rate,” including Example A. The linked page is archived; no claim about a current course edition is needed.
4. **Standardization formula:** National Cancer Institute, SEER*Stat Help, [“Rate Algorithms”](https://seer.cancer.gov/help/seerstat/equations-and-algorithms/rate-algorithms), “Crude Rate,” then the age-adjusted-rate paragraph, formula and definitions of `count`, `pop`, and `stdpop`. The example uses positive exposures, so none of that software's zero-denominator conventions is needed.
5. **Interpretation:** National Center for Health Statistics, *Health, United States*, [“Age adjustment”](https://www.cdc.gov/nchs/hus/sources-definitions/age-adjustment.htm), opening direct-method definition and its warning that the adjusted rates are relative indexes rather than actual measures of risk. The noncausal conclusion above additionally follows from the absence of any causal design or assumptions in this exercise.
