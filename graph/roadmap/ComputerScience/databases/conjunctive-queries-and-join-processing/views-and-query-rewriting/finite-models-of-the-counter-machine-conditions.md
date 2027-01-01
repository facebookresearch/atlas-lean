# Finite models of the counter-machine conditions carry a halting run

Among finite structures, the conditions of [the unary views encoding a counter-machine run](counter-machine-conditions-in-unary-views.md) can be met exactly when the machine halts; among infinite structures they can also be met when it does not halt.

Let $M$ be a two-counter machine and $\sigma_M$, the views and the conditions 1 to 9 be those of that page.

1. **Finite models.** If some finite $\sigma_M$-structure satisfies conditions 1 to 9, then $M$ halts when it is started with both counters zero.
2. **Converse.** If $M$ halts when it is started with both counters zero, then some finite $\sigma_M$-structure satisfies conditions 1 to 9.
3. **Infinite models.** If $M$ does not halt when it is started with both counters zero, then conditions 1 to 9 still have an infinite model.

So the conditions reduce halting to finite satisfiability, and not to satisfiability over arbitrary structures.

## Depends on

- [The unary views encoding a counter-machine run](counter-machine-conditions-in-unary-views.md)
- [Interpreting a first-order language](../../../../Logic/model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md)
- [One step of a counter machine](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/counter-step.md): use two registers and identify all halted instruction positions with a single halt label.

## Proof depends on

- [Distinct times on a run from zero](distinct-times-on-a-run-from-zero.md)
- [A finite chain model of a halting run](a-finite-chain-model-of-a-halting-run.md)
- [An isolated halt beside an infinite run](an-isolated-halt-beside-an-infinite-run.md)

## Expansion

Check the nine conditions against the proof of Theorem 5.1, especially the scope of the predecessor requirement and the absence of a reachability test on the halting witness. Use a halt label even when no computation from zero reaches it. The finite argument uses distinct times, not distinct machine configurations.

## Sources

- The main result is derived here.
- James Bailey, Guozhu Dong and Anthony Widjaja To, "Logical Queries over Views: Decidability and Expressiveness", ACM Transactions on Computational Logic 11(2), pp. 1–35, 2010, <https://doi.org/10.1145/1656242.1656243>; proof of Theorem 5.1 in Section 5 of arXiv:0803.2559v1, <https://arxiv.org/abs/0803.2559v1> (not read; unverified), for the reduction.
