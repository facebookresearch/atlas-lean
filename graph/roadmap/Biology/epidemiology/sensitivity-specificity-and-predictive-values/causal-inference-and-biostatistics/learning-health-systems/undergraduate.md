# Undergraduate learning health systems: follow the denominator

At the fictional Orchard Clinic, the dashboard says adverse events fell. The team also changed which follow-up forms it reviews. Did care improve, or did the dashboard start counting a different set of episodes? Follow one learning cycle and write the sentence the evidence permits.

**Entry skills.** Descriptive statistics and basic probability: fractions, percentage points, medians and independent trials. Begin with [undergraduate biostatistics, part I](../undergraduate-biostatistics.md): it teaches how to choose an endpoint and denominator. This course follows what happens to both on the *next* measurement. No clinical training or access to records is needed. Every count is invented.

**Objectives.** By the end you can specify who was eligible, attach the right denominator to a measure, read rates in time order, and show how poorer follow-up can look like a better outcome. The units below build one report in order.

## 1. Encounter: what is one opportunity for an event?

An episode starts at an eligible clinic visit. Count the first visit per person in the intake period; subsequent contacts about that episode are follow-up, not new entries. In this exercise the periods use disjoint cohorts. Set day zero at the index visit. The outcome is any unplanned return within days 1–14 inclusive, including a return outside this clinic. The cutoff is day 14 after the last entry in each cohort. A known negative requires complete ascertainment over the window, not absence of a local form. Assume that statuses designated known are correctly classified.

**Deliverable:** a counting rule someone else could apply. If two of ten episodes are events, the episode risk is 2/10. Give each event episode four contacts in total and each other episode one. Copying the episode label to every contact gives 8/16 positive contact rows. The outcome of no episode changed; the unit and its weight did.

## 2. Recording: which parts of the system should be measured?

Carry forward the episode rule. Use [eligible, recorded and event counts](cohort-counts.md). For each period report four quantities, not just one percentage:

| Question | Numerator / denominator | Meaning |
|---|---|---|
| What happened? | True event episodes / all eligible episodes | Target outcome; not usually recoverable from these counts. |
| What was seen? | Known event episodes / episodes with known status | Recorded outcome measure, undefined if no status is known. |
| Was follow-up completed? | Episodes with known status / eligible episodes | Process measure: coverage. |
| Was there a cost elsewhere? | Total staff minutes spent reconciling follow-up / eligible episodes | Balancing measure, from a separate complete aggregate in this exercise. |

**Check:** a hypothetical 200 reconciliation minutes for 100 eligible episodes is 2 minutes per eligible episode, not 2 minutes per returned form. Explain why more completed forms can be a process success without an outcome benefit. See IHI, [*Measuring for Improvement*, Lesson 1, “Measurement Fundamentals”](https://www.ihi.org/sites/default/files/lms/legacy/education/IHIOpenSchool/Courses/Documents/SummaryDocuments/QI%20103%20SummaryFINAL.pdf).

## 3. Aggregate measurement: look in time order before pooling

Each column is one intake week; all cohorts have finished their 14-day windows. The divider marks a change in **recording** workflow. Make a run chart: put week on the horizontal axis and known events per known outcome on the vertical axis. Draw a horizontal line at the pre-change median, mark the workflow change, and plot coverage on a second panel. Do not interpolate clinical outcomes for unrecorded episodes.

| Intake week | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Eligible | 25 | 25 | 25 | 25 | 25 | 25 | 25 | 25 |
| Known outcomes | 20 | 20 | 20 | 20 | 15 | 10 | 15 | 10 |
| Known events | 1 | 3 | 2 | 2 | 1 | 0 | 1 | 1 |

**Run chart, recorded event proportion.** Each dot is one weekly proportion; the vertical bar separates workflows. The 10% row marks the pre-change median. The spacing of the rows below is categorical; use the numeric labels for a scaled plot.

```text
             intake week →  1  2  3  4 | 5  6  7  8
                  15%          ●       |
     baseline →   10%             ●  ● |          ●
                 1/15                  | ●     ●
                   5%       ●          |
                   0%                  |    ●
```

**Read the chart.** Before: 5%, 15%, 10%, 10%; median 10%. After: 1/15, 0, 1/15, 1/10. The pooled after proportion weights weeks by **known outcomes**, not equally. Baseline coverage was 4/5 every week; it alternates between 3/5 and 2/5 afterward. A two-period comparison hides that alternating coverage. Eight points illustrate ordering; they do not establish a trend or its cause. See IHI, same summary, Lesson 2, “Displaying Data.”

**Stable-sampling exercise.** In a separate benchmark, fix $n>0$ known episodes. If their event indicators are independent Bernoulli variables with common probability $p$, the event count has variance $np(1-p)$, so the proportion has variance $p(1-p)/n$. This describes variation under that model, not missing outcomes. **Break independence:** duplicate one fair binary label onto two rows. The row mean is the original label, with variance $1/4$, not the independent-pair value $1/8$. Use [the binomial variance result](../../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/binomial-distribution/variance-of-has-law-binomial.md) and [OpenStax, *Introductory Statistics* 2e, §4.3](https://openstax.org/books/introductory-statistics-2e/pages/4-3-binomial-distribution).

## 4. Review and revised workflow: what did the team learn?

Before the change, the team summarized all returned channels. After reviewing the time spent reconciling forms, it switched, **in this fictional scenario**, to a shorter recording queue. Some channels no longer reach the dashboard before the cutoff. That policy changes the observation process; the table alone says nothing about what unrecorded episodes experienced. Draw the loop: encounter → status recorded or unresolved → counts → team review → recording rule for the next period → new counts.

**Case-mix exercise.** Even with full follow-up and no repeated episodes, suppose one group has risk 3/10 and another 1/10 in both periods. If the higher-risk group falls from 3/4 of entrants to 1/4, the aggregate risk falls from 1/4 to 3/20. Check each weighted sum. Here the eligible population really changed; the two within-group risks did not. This is a different explanation from selective recording.

## 5. Capstone: sign the dashboard note, then design the next measurement

Pool the four weeks on each side. Before, 8 of 80 recorded outcomes among 100 eligible episodes give $8/80=1/10$. After, 3 of 50 among 100 give $3/50$. **Recorded events fell by 4 percentage points; coverage fell from 80% to 50%.** Do not call that a four-point fall in risk for all eligible episodes.

Test the claim with two stories. If none of the unresolved episodes had an event, the complete totals are 8 before and 3 after. If instead none of the 20 unresolved before and all 50 unresolved after had events, the totals are 8 and 53. Both stories reproduce the entire displayed table. Recommend for the *paper exercise* a new aggregate giving the number checked and the number of events found among previously unresolved episodes in each period under the same endpoint definition. More copies of already-returned forms would not help. The [graduate capstone](graduate.md) finds the most extreme compatible changes.

**Frontier question (empirical).** Would a second, independent ascertainment source capture the same mix of unresolved returns in each period? Weiskopf and Weng's [2013 review, “Results” on completeness and assessment methods](https://pmc.ncbi.nlm.nih.gov/articles/PMC3555312/) motivates the question; it does not answer it for this clinic. A fictional validation table from complete reference follow-up cross-tabulated by period and original recording status would answer it for these cohorts. An observed change in the dashboard alone would not.

**Exit ticket for graduate work.** Hand over the cohort rule, the eight-point chart, the three count columns and two observationally indistinguishable stories. Identify which measure would change if the recording queue alone changed. Add study design, missing-data mechanisms and causal inference before starting the graduate track.

**Curriculum anchor.** Central Oregon Community College's [HIM 271, “Course learning outcomes” and “Content outline”](https://catalog.cocc.edu/course-outlines/him-271/) motivates monitoring, graphical reporting and improvement review. It is not the source of the probability model.
