# The sharing incentive forces an equal split of the unchanged resource

Two users each have an unlimited supply of divisible tasks. Their respective demands per task are $(2,1)$ and $(1,2)$ in absolute units of two divisible resources. Let $c>0$. With the first capacity fixed at $c$ and the second raised from $c$ to $4c$, let $x,y$ be feasible task counts at the new capacities. Thus $x,y$ are nonnegative real numbers with

$$
2x+y\le c,\qquad x+2y\le 4c.
$$

Suppose the pair satisfies the sharing incentive: $x$ and $y$ are each at least the number of tasks the corresponding user could run with $(c/2,2c)$, the equal split of the new capacities.

Then the tasks of each user consume exactly half of the first resource:

$$
2x=y=c/2.
$$

## Depends on

- [Task demands of the Leontief multi-resource allocation model](leontief-multi-resource-allocation-model.md)

## Proof depends on

None.

## Sources

- A. Ghodsi, M. Zaharia, B. Hindman, A. Konwinski, S. Shenker and I. Stoica, [Dominant Resource Fairness: Fair Allocation of Multiple Resource Types](https://www.usenix.org/legacy/event/nsdi11/tech/full_papers/Ghodsi.pdf), NSDI 2011, §3 (p. 3, sharing incentive), §4.1 (p. 4, task counts and capacities) and §6.1.3 (p. 8, proof of Theorem 6 after quadrupling the second capacity). See §6.2 (p. 8) for divisibility and Appendix A (p. 13) for identical tasks in unlimited supply.
