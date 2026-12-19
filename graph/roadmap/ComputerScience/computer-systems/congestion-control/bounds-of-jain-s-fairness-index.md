# Bounds of Jain's fairness index

For $n \ge 1$ and an allocation $x \in [0, \infty)^n \setminus \{0\}$, [Jain's fairness index](jain-s-fairness-index.md) satisfies $1/n \le F(x) \le 1$.

The upper bound is the Cauchy–Schwarz inequality $(\sum_i x_i)^2 \le n \sum_i x_i^2$; the lower bound follows from $\sum_i x_i^2 \le (\sum_i x_i)^2$ for nonnegative $x_i$.

## Remarks

The source's claims beyond the statement above. For the index $F(x) = (\sum x_i)^2 / (n \sum x_i^2)$: "(a) The fairness is bounded between 0 and 1 (or 0% and 100%). A totally fair allocation (with all $x_i$'s equal) has a fairness of 1 and a totally unfair allocation (with all resources given to only one user) has a fairness of $1/n$ which is 0 in the limit as $n$ tends to $\infty$." "(b) The fairness is independent of scale, i.e., unit of measurement does not matter." "(c) The fairness is a continuous function. Any slight change in allocation shows up in the fairness." "(d) If only $k$ of $n$ users share the resource equally with the remaining $n - k$ users not receiving any resource, then the fairness is $k/n$." (Section 1.4.) The page [Fairness scale](chiu-jain-aimd-congestion-control/fairness-scale.md) states the independence of scale.

## Sources

- D.-M. Chiu and R. Jain, "Analysis of the increase and decrease algorithms for congestion avoidance in computer networks", *Computer Networks and ISDN Systems* 17(1):1–14, 1989, Section 1.4, properties (a)–(d) of the fairness index.
