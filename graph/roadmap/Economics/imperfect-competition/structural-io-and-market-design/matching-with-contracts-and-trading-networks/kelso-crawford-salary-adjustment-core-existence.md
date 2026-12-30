# Kelso–Crawford salary-adjustment process and nonemptiness of the core

When every firm's hiring demand satisfies gross substitutes in a Kelso–Crawford job market with discrete salary increments, the firm-proposing salary-adjustment process terminates in finitely many rounds at a strict-core allocation.

Consider a [Kelso–Crawford job-matching market](kelso-crawford-job-matching-market.md) with finite sets $F$ and $W$, bounded discrete salary grids, and every firm satisfying the gross-substitutes condition. Initialize every worker's offered salary by every firm at its minimum grid value. In each round:

1. Each firm $f$ makes offers at current salaries to the workers in its demand set $C_f(s_f)$.
2. Each worker $w$ holds her most-preferred offer received and rejects all others.
3. Any firm $f$ rejected by worker $w$ raises its salary offer to $w$ by one discrete increment (until exceeding $w$'s profitable ceiling), while keeping accepted offers unchanged.

**Theorem (Kelso–Crawford 1982, Theorem 1).** Under gross substitutes:

1. No firm ever withdraws an offer previously accepted by a worker until that worker rejects it (gross substitutes preserves held workers when rejected workers' salaries rise).
2. Because salaries are nondecreasing on a finite grid, the salary-adjustment process terminates in finitely many rounds at an individually rational allocation $(\mu^*, s^*)$ that lies in the **strict core**.

**Proof sketch.** Between rounds, firm $f$'s effective salary vector increases only for workers who rejected $f$; gross substitutes guarantees every worker currently holding $f$'s offer remains in $C_f$, so workers' utilities rise monotonically while firms' offered salaries rise monotonically on a finite grid. At termination, every firm hires its optimal subset at final offers and no rejected worker prefers a lower-or-equal feasible offer from another firm, ruling out any blocking coalition.

## Depends on

- [Kelso–Crawford job-matching market with gross substitutes](kelso-crawford-job-matching-market.md)
- [Individually rational allocations in a Kelso–Crawford market](kelso-crawford-individually-rational-allocation.md)
- [Strict core of a Kelso–Crawford market](kelso-crawford-strict-core.md)

## Proof depends on

- [Kelso–Crawford job-matching market with gross substitutes](kelso-crawford-job-matching-market.md)
- [Individually rational allocations in a Kelso–Crawford market](kelso-crawford-individually-rational-allocation.md)
- [Strict core of a Kelso–Crawford market](kelso-crawford-strict-core.md)

## Sources

- Alexander S. Kelso Jr. and Vincent P. Crawford, "Job Matching, Coalition Formation, and Gross Substitutes", *Econometrica* 50(6):1483–1504, 1982, [doi:10.2307/1913392](https://doi.org/10.2307/1913392), Section 3, Theorem 1 (pp. 1488–1492).
