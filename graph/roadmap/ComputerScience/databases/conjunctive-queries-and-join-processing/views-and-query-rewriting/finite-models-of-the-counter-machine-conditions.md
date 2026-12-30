# Finite models of the counter-machine conditions carry a halting run

Among finite structures, the conditions of [the unary views encoding a counter-machine run](counter-machine-conditions-in-unary-views.md) can be met exactly when the machine halts; among infinite structures they can also be met when it does not halt.

Let $M$ be a two-counter machine and $\sigma_M$, the views and the conditions 1 to 9 be those of that page.

1. **Finite models.** If some finite $\sigma_M$-structure satisfies conditions 1 to 9, then $M$ halts when it is started with both counters zero.
2. **Converse.** If $M$ halts when it is started with both counters zero, then some finite $\sigma_M$-structure satisfies conditions 1 to 9.
3. **Infinite models.** If $M$ does not halt when it is started with both counters zero, then conditions 1 to 9 still have an infinite model.

So the conditions reduce halting to finite satisfiability, and not to satisfiability over arbitrary structures.

## Expansion

A good expansion first compares the statement with the proof of Theorem 5.1 in the paper cited below. It then states separately:

- the run that starts at an element of $\mathit{zero}$ and follows $\mathit{succ}$, and why it cannot repeat an element;
- the finite structure given by a halting run;
- the infinite structure given by a run that does not halt, with a separate element for condition 6.

## Depends on

- [The unary views encoding a counter-machine run](counter-machine-conditions-in-unary-views.md)

## Proof depends on

None.

## Sources

- The main result is derived here.
- James Bailey, Guozhu Dong and Anthony Widjaja To, "Logical Queries over Views: Decidability and Expressiveness", ACM Transactions on Computational Logic 11(2), pp. 1–35, 2010, <https://doi.org/10.1145/1656242.1656243>; proof of Theorem 5.1 in Section 5 of arXiv:0803.2559v1, <https://arxiv.org/abs/0803.2559v1> (not read; unverified), for the reduction.
