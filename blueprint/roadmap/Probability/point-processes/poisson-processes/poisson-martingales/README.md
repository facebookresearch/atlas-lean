# Poisson martingales

A Poisson count is not in general a martingale. Its independent increments allow three compensations: subtract the expected count, subtract the variance from the square of the compensated count, or normalize the exponential of the count by its mean. All three use the natural filtration of the count.

The statement pages treat positive rates. At rate zero the [increment law](../is-poisson-process.md) gives $N_t=0$ almost surely for each fixed $t$: the time-zero count is zero almost surely, and the [Poisson mass at zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Poisson/Basic.lean#L49 "ProbabilityTheory.poissonMeasure_singleton") with parameter zero is one. Thus the three expressions are zero, zero and one, respectively, almost surely at each fixed time.

## Statements

- [A future Poisson increment is independent of the natural past](poisson-future-increment-independent-of-past.md)
- [Compensated Poisson martingale](compensated-poisson-martingale.md)
- [Squared compensated Poisson martingale](squared-compensated-poisson-martingale.md)
- [Exponential Poisson martingale](exponential-poisson-martingale.md)

## Background

- [Independent increments for the exponential-waiting-time construction](../has-law-count-increments.md)

In the unit-pair-rate Kingman clock construction, each fixed pair clock has compensator $t$. For a fixed set of $b$ blocks, the superposition of its independent candidate pair clocks has rate $\binom b2$. Actual coalescences are counted using the changing set of active blocks, so the fixed-set superposition does not give a constant-rate Poisson model for that count. Identifying its compensator is a separate, state-dependent argument.

## Sources

- R. Durrett, *Probability: Theory and Examples*, 5th ed. (2019), <https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf>, §3.7, for independent Poisson increments.
- Lorenzo Naranjo, *Stochastic Foundations for Finance*, [Poisson Processes](https://lorenzonaranjo.com/class-materials/stochastic-processes/notes/poisson-processes.html), section “Martingales of the Poisson Process”.
- Jon A. Wellner, *Statistics 522, Problem Set 4 Solutions* (13 February 2020), problem 2, <https://sites.stat.washington.edu/jaw/COURSES/520s/522/PROBSETS.522.20/sol.ps4.20.pdf>.
