# Halting excludes every real-time model

Let $M$ be a [two-counter machine](two-counter-configurations-in-time-blocks.md)
with halt label $n$. Suppose its run from $(1,0,0)$ reaches label $n$
after $b\ge 0$ steps, with arbitrary final counter values.

Every real-time interpretation satisfying the fixed facts $\mathcal D_0$
and the [rules of $\Pi_M^\circ$](diamond-rules-for-two-counter-instructions.md)
represents the run in blocks $0,\ldots,b$ and satisfies $P_n$ at time $4b$.
Consequently no interpretation on $\mathbb R$ satisfies both $\mathcal D_0$
and the full program $\Pi_M$ containing $\bot\leftarrow P_n$.
This includes $b=0$ when the entry label is the halt label.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Truth of a propositional metric atom on the real line](datalogmtl-real-time-truth.md)
- [Consistency of propositional datalogMTL with diamonds in rule heads](datalogmtl-diamond-consistency.md)
- [Two-counter configurations in real-time blocks](two-counter-configurations-in-time-blocks.md)
- [Diamond rules for two-counter instructions](diamond-rules-for-two-counter-instructions.md)

## Proof depends on

- [A machine step forces the next block](forced-counter-updates-between-blocks.md)

## Expansion

Check that the fixed facts together with the exclusion constraints force
the initial representation. Carry the representation through every finite
prefix without assuming a least model or the particular choice of points
used to construct a model for an infinite run.

## Sources

The exclusion of all models is derived here from the [forced updates](forced-counter-updates-between-blocks.md).
