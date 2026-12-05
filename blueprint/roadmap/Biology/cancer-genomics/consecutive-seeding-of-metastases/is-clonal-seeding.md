# The seeding model of one clone, at fixed times

Cells of the clone arrive at the
metastatic site as a Poisson process of rate `lam`, starting at time `0` with an empty site: the
interarrival times `T 0, T 1, …` are i.i.d. exponential of rate `lam`, so `count T` is a Poisson
process of rate `lam` (`PoissonProcess.isPoissonProcess_count`) and the `(j + 1)`-th cell arrives
at `arrivalTime T (j + 1)`. In the source each arriving cell founds an independent linear
birth–death process with division rate `b` and death rate `d`; this structure assumes only what
that implies at each fixed time `t`: given the arrival times, the sizes `X t j` at time `t` of the
lineages founded by the cells that arrived in `[0, t]` are independent, the `j`-th with Kendall's
law `LinearBirthDeath.prob b d (t - arrivalTime T (j + 1))` of a linear birth–death process
started from one cell and run for the age of the lineage. It does not relate `X s j` to `X t j`
for `s ≠ t`, so it does not make the sizes of a lineage a birth–death trajectory (for example, it
does not say that a lineage of size `0` stays extinct). The clone size at a time `t` depends on
the lineages only through their sizes at that time, which is all the results below use.
