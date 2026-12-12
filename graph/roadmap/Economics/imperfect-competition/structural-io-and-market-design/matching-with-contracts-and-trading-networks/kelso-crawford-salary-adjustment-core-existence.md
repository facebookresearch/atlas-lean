# Kelso–Crawford salary-adjustment process and nonemptiness of the core

In a [Kelso–Crawford job-matching market](kelso-crawford-gross-substitutes-job-market.md) with finite sets $F$ of firms and $W$ of workers, let $S(f,w)$ be the finite salary grid of firm $f$ for worker $w$. Assume that every firm's chosen hiring sets satisfy gross substitutes. Start each offer at the lowest salary of its grid.

1. Each firm offers jobs to its chosen hiring set at its current salaries.
2. Each worker holds an offer that gives her the greatest utility among offers worth at least her unemployment utility, if she has any. She may choose any tied best acceptable offer and rejects the other offers.
3. Each rejected firm moves to the next salary on its grid for that worker, keeping all its other salaries fixed. Once the grid is exhausted, the firm uses a salary above all its feasible salaries and all differences of its gross products, at which its chosen hiring set never includes that worker.

The process stops when no offer is rejected. Each worker then takes her only offer, if she has one, and otherwise remains unemployed.

**Theorem.** Every held offer is made again in the next round at the same salary. Whenever a round rejects an offer, the process can continue. It stops within $\sum_{f\in F}\sum_{w\in W}|S(f,w)|$ salary-adjustment rounds, for every resolution of ties. The terminal allocation is individually rational and in the core. That means there is no firm and group of workers that can make the firm and every worker in the group strictly better off using feasible salaries.

**Proof sketch.** Gross substitutes preserves held offers when other salaries rise. Each rejection round advances at least one salary level, which gives the bound. A worker who rejected a salary along the way ends with utility at least as high as that offer. A coalition that strictly improves all its workers must therefore pay each of them at least the firm's final salary level for that worker. The firm's terminal hiring set maximizes its profit at its final salaries, ruling out a strict improvement for that firm as well.

## Depends on

- [Kelso–Crawford many-to-one job-matching market with gross substitutes](kelso-crawford-gross-substitutes-job-market.md)

## Proof depends on

- [Kelso–Crawford many-to-one job-matching market with gross substitutes](kelso-crawford-gross-substitutes-job-market.md)

## Sources

- Alexander S. Kelso Jr. and Vincent P. Crawford, "Job Matching, Coalition Formation, and Gross Substitutes", *Econometrica* 50(6):1483–1504, 1982, [doi:10.2307/1913392](https://doi.org/10.2307/1913392), Section 3 (pp. 1488–1489) for steps R1–R5 and Section 4 (p. 1489) for Theorem 1. The paper starts each worker's salary at her indifference salary and increases it in integer steps. The version above uses finite salary grids, allows unemployment at termination, and gives a bound in terms of the grid sizes.
