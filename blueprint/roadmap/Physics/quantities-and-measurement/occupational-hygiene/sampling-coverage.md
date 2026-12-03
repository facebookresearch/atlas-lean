# Time coverage of a personal sampling schedule

A schedule's **time coverage** is the fraction of the target shift for which there is a usable personal interval measurement of the specified quantity. A sampler can be precise and still cover the wrong task, place or time.

**Definition.** Fix one worker, one measurand, a shift of duration $T>0$ and finitely many usable [personal observation windows](worker-task-window.md) inside it. First draw their union on the shift clock; count each minute only once. If the resulting disjoint pieces have durations $d_i$, coverage is $\sum_i d_i/T$. No usable time gives zero coverage, not zero concentration. Two collocated samplers running side by side for an hour add a replicate, not a second hour. Two overlapping integrated samples cannot in general be cut into separate concentration results just because their clock times can be split.

Choose the design by the question:

- **One integrated sample over the whole shift:** it can estimate the shift mean under an appropriate method, but it cannot locate the high task within the shift.
- **Consecutive samples at task changes:** log every start, stop and change of task. The separate interval results can be combined later with duration weights. A break outside the sampling record remains part of the shift if it is inside the target window.
- **Short or spot readings:** use these to investigate when a process changes. A display read once at the bench cannot stand for the remaining shift without a sampling or constancy assumption. If the display averages over a short response window, record that window rather than calling it instantaneous.

**Where should the inlet go?** Before following the worker from the bench to dispatch, compare the process with the [well-mixed ventilation balance](../../not-yet-classified/part-09/ventilation-balance/ventilation-concentration-has-deriv-at.md). A single room concentration assumes mixing; a worker leaning over a localized source and a fixed monitor by a door need not see the same air. Record the ventilation state and keep an area reading as context. Neither the room prediction nor the fixed monitor extends personal time coverage.

## Depends on

- [A worker, task, instrument and observation window](worker-task-window.md)

## Proof depends on

None.

## Sources

- [OSHA Technical Manual, Section II, chapter 1 (2023), III.B “On-Site Sampling Plan Adjustments and Sampling Protocol,” III.D “Overview of the Sampling Process,” and IV.D.4, “Full-period, Consecutive Sampling”](https://www.osha.gov/otm/section-2-health-hazards/chapter-1): task selection, employee mobility, recording times and composing consecutive sample periods. Here “whole shift” means the actual target window, not a regulatory minimum sampling duration.
- [OpenStax, *Calculus Volume 1*, §5.2, “Properties of the Definite Integral,” equation (5.14)](https://openstax.org/books/calculus-volume-1/pages/5-2-the-definite-integral): apply interval additivity to the constant function one to count elapsed time.
- [Arnold, Shao and Ramachandran (2017), “Evaluating well-mixed room and near-field–far-field model performance under highly controlled conditions,” Introduction, Figures 1a–b and Methods, Table I](https://pmc.ncbi.nlm.nih.gov/articles/PMC11249608/): distinguish the one-box mixing assumption from spatially different sampling locations.
