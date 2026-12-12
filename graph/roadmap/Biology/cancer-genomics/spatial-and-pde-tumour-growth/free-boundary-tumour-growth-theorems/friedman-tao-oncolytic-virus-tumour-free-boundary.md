# Friedman-Tao theorem on a free-boundary model of a virus that replicates selectively in tumour cells

For a free-boundary model of a virus replicating selectively in tumour cells, solutions are global and unique, and explicit conditions on infection rate and burst size decide whether the tumour is eliminated or persists.

Consider radially symmetric densities of uninfected tumour cells $x$, infected cells $y$, dead cells $n$ and free virus $v$ in a tumour $\{r < R(t)\} \subset \mathbb{R}^3$, with $x + y + n$ constant, cells transported by a common velocity determined by proliferation and removal, virus diffusing and produced by lysis of infected cells, and infection rate $\beta > 0$ and burst size $b > 0$ as in the Wu–Byrne–Kirn–Wein model of the source.

**Theorem (Friedman–Tao 2003).** Under the hypotheses above the problem has a unique global solution with $R(t) > 0$, and the source gives explicit thresholds: if the viral replication parameters are large enough relative to the tumour proliferation rate then

$$
\lim_{t \to \infty} R(t) = 0 \quad (\text{tumour elimination}),
$$

while below the threshold the radius stays bounded away from zero and approaches a positive steady state or grows. The analysis uses characteristics for the cell densities and parabolic estimates for the virus.

## Depends on

None.

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md)
- [Weak maximum principle for the heat equation](../../../../Analysis/partial-differential-equations/heat-equation/exists-mem-parabolic-boundary-is-max-on.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Free-boundary system for tumour cell populations and virus
2. Existence and uniqueness via characteristics and fixed-point arguments
3. Asymptotic behaviour: elimination versus persistence thresholds

## Sources

- [A. Friedman and Y. Tao, *Analysis of a model of a virus that replicates selectively in tumor cells*, J. Math. Biol. 47 (2003), 391-423](https://doi.org/10.1007/s00285-003-0199-5)
