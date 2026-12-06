# Roofline bound

Let a kernel perform $W > 0$ floating-point operations with $Q > 0$ bytes of memory traffic, so that its operational intensity is $I = W/Q$, and let a machine have peak rate $\pi > 0$ and peak bandwidth $\beta > 0$, with [roofline](roofline-model.md) $P(I) = \min(\pi, \beta I)$ and ridge point $I^\ast = \pi/\beta$.

**Theorem.**

1. **Bound.** If an execution of the kernel takes time $T > 0$ with $T \ge W/\pi$ (no faster than its operations at peak rate) and $T \ge Q/\beta$ (no faster than its traffic at peak bandwidth), then its attained rate satisfies $W/T \le P(I)$.
2. **Regimes.** $P(I) = \beta I < \pi$ for $0 < I < I^\ast$, and $P(I) = \pi$ for $I \ge I^\ast$.
3. **Shape.** $P$ is continuous and nondecreasing on $(0, \infty)$, and strictly increasing on $(0, I^\ast]$.

The bound follows from $W/T \le \pi$ and $W/T \le \beta W/Q = \beta I$. It needs no assumption about overlap of computation and data movement: if operations and transfers overlap perfectly, the execution time approaches $\max(W/\pi, Q/\beta)$ and the bound is attained; if they do not overlap, the attained rate is lower. The regimes say where optimization effort should go: below the ridge point only more bandwidth or less traffic (higher intensity) raises the bound, above it only a higher operation rate does.

## Expansion

Statement prerequisites:

- [Roofline model](roofline-model.md)

## Sources

- S. W. Williams, A. Waterman and D. A. Patterson, *Roofline: An Insightful Visual Performance Model for Floating-Point Programs and Multicore Architectures*, Technical Report UCB/EECS-2008-134, EECS Department, University of California at Berkeley, 17 October 2008, Section 3, "The Roofline Model" (the attainable-performance formula and the memory-bound and compute-bound sides of the ridge point) and Section 4, whose opening paragraph presents the roofline as an upper bound on a kernel's performance. Published as "Roofline: an insightful visual performance model for multicore architectures", *Communications of the ACM* 52(4) (2009), 65–76, doi:10.1145/1498765.1498785; the section numbers given here are those of the report. <https://www2.eecs.berkeley.edu/Pubs/TechRpts/2008/EECS-2008-134.pdf>
