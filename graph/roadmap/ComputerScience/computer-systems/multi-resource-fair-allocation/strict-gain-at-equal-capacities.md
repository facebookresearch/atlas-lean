# A strict gain over the equal split at equal capacities

Two users each have an unlimited supply of divisible tasks. Each task of the first user needs $(2,1)$ units of two divisible resources, and each task of the second needs $(1,2)$. Each resource has capacity $c>0$. A feasible pair of task counts $x,y$ consists of nonnegative real numbers satisfying

$$
2x+y\le c,\qquad x+2y\le c.
$$

Suppose the pair satisfies the sharing incentive: $x$ and $y$ are each at least the number of tasks the corresponding user could run with $(c/2,c/2)$. Suppose also that the pair is Pareto efficient: no feasible pair increases one count without reducing the other.

Then at least one user consumes more than half the resource it needs in greater quantity:

$$
2x>c/2\quad\text{or}\quad 2y>c/2.
$$

## Depends on

- [Task demands of the Leontief multi-resource allocation model](leontief-multi-resource-allocation-model.md)

## Proof depends on

None.

## Sources

- A. Ghodsi, M. Zaharia, B. Hindman, A. Konwinski, S. Shenker and I. Stoica, [Dominant Resource Fairness: Fair Allocation of Multiple Resource Types](https://www.usenix.org/legacy/event/nsdi11/tech/full_papers/Ghodsi.pdf), NSDI 2011, §3 (p. 3, sharing incentive and Pareto efficiency), §4.1 (p. 4, task counts and capacities) and §6.1.3 (p. 8, proof of Theorem 6 before the capacity increase). See §6.2 (p. 8) for divisibility and Appendix A (p. 13) for identical tasks in unlimited supply.
