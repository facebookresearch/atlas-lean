# Eligible, recorded and event counts for an episode cohort

A dashboard can count outcomes with two different denominators: all eligible episodes, or only episodes whose outcome was recorded. The recording fraction tells us how far those denominators are apart.

**Definition.** Fix one period, a finite set of eligible episodes and one binary endpoint at a fixed horizon for each episode. Write $N>0$ for the number eligible, $r$ for the number whose status is known and $e$ for the number with a known positive status. Count each episode once and assume the known statuses are correct. Then $0\le e\le r\le N$. Coverage is $r/N$; the recorded event proportion is $e/r$ only when $r>0$. The all-episode event proportion is the number of true events divided by $N$, whether or not they were recorded.

## Why the three counts matter

Fix eligibility before checking follow-up. An encounter that supplies another observation of an existing episode does not create another eligible episode. An unresolved status contributes one eligible episode, not one known negative. The event rate here is a **risk over the specified window**, not an incidence rate per unit of time.

In an invented period, 8 events among 80 known outcomes in 100 eligible episodes give 10% recorded events and 80% coverage. The ratio 8/100 counts **known** events per eligible episode. It is not the full event proportion unless every unresolved episode was in fact negative. If none are recorded, coverage is zero; the recorded event proportion is undefined, not zero.

## Depends on

- [Fixed-horizon event status](../fixed-horizon-event-status.md)

## Proof depends on

None. This is a definition.

## Sources

- Institute for Healthcare Improvement, [*Measuring for Improvement*, Lesson 1, “Measurement Fundamentals”](https://www.ihi.org/sites/default/files/lms/legacy/education/IHIOpenSchool/Courses/Documents/SummaryDocuments/QI%20103%20SummaryFINAL.pdf), on specifying a measure, its collection plan and baseline.
- Horowitz and Manski, [*Nonparametric Analysis of Randomized Experiments With Missing Covariate and Outcome Data*](https://doi.org/10.1080/01621459.2000.10473902), §2.1; [open author version, revised June 1999](https://eml.berkeley.edu/symposia/nsf99/papers/horowitz.pdf). Use the binary response/outcome distinction, here with one fixed cohort and no covariates.
