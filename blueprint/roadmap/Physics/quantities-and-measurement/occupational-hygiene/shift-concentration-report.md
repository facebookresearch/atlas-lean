# A duration-weighted shift concentration report

A concentration report names the worker, the averaging window and its denominator. Use the worker's elapsed time in each interval as its weight, not the number of readings, the volume of the room or a nominal eight hours.

**Definition.** Partition the worker's shift of duration $T>0$ into a nonempty finite sequence of consecutive [time windows](worker-task-window.md) with durations $d_i>0$ summing to $T$. Let $c_i$ be the time mean of the same personal mass concentration in window $i$, expressed throughout in mg/m³, whether or not the window was sampled. The full-shift mean is the [weighted mean](../../../Biology/statistical-genetics/mendelian-randomization/weighted-mean.md) with weights $d_i$:

$$
\bar c_T=\frac{\sum_i d_i c_i}{T}.
$$

Each product has units of concentration times time; division by shift time restores concentration units. The identity applies to true interval means even if concentration fluctuates. When calibrated samples *estimate* those means, the same calculation yields a shift **estimate**, not an exact physical measurement. A spot value cannot be promoted to an interval mean merely by multiplying it by the interval's length.

**Check against a published record.** A [full-period consecutive sampling schedule](sampling-coverage.md) is one way to measure every window. The consecutive-sample example in OSHA's Table J.1 gives two 240-minute samples, 6.26 and 5.85 mg/m³. Their products sum to 2906.4 mg·min/m³; dividing by the covered 480 minutes gives **6.055 mg/m³**, the result printed in step 1. The ordinary mean happens to agree because the durations match. No limit comparison is part of this report.

**Partially observed shift.** If only $O$ minutes were observed, $0<O<T$, let $S$ be the sum of the observed duration–concentration products. Report $S/O$ as the **covered-time mean**, alongside $O/T$, the task log, method, units and qualifiers. It is not the full-shift mean. Dividing $S$ by $T$ instead gives the full-shift value only if the missing interval contributes zero. When $O=0$, there is no covered-time mean to report. OSHA's eight-hour calculation in IV.D.1, equation (5), assigns zero to unsampled time by convention. That convention is not evidence that the worker's concentration was zero.

## Depends on

- [A worker, task, instrument and observation window](worker-task-window.md)
- [Weighted mean](../../../Biology/statistical-genetics/mendelian-randomization/weighted-mean.md)

## Proof depends on

None.

## Sources

- [NIST, *Dataplot Reference Manual*, Statistics LET subcommands, “Weighted Mean,” equation (2-20)](https://www.itl.nist.gov/div898/software/dataplot/refman2/ch2/weigmean.pdf): normalized weighted sum. Here the weights are elapsed durations and their total must be positive.
- [OpenStax, *Calculus Volume 1*, §5.2, equation (5.14) and “Average Value of a Function”](https://openstax.org/books/calculus-volume-1/pages/5-2-the-definite-integral): adjacent interval totals add; a time mean is a total divided by duration.
- [OSHA Technical Manual, Section II, chapter 1 (2023), Appendix J, “Example Calculation for Full-Period Consecutive Sampling,” Table J.1 and step 1](https://www.osha.gov/otm/section-2-health-hazards/chapter-1): source of both sample durations, both concentrations and the printed mean. The example here uses the measurement calculation only.
