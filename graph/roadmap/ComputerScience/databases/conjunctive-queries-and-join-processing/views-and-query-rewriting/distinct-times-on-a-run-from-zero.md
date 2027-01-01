# Distinct times on a run from zero

Suppose a structure satisfies the counter-machine conditions 1 to 5 and 7 to 9. Choose any $t_0$ in $\mathit{zero}$. Follow $\mathit{succ}$ from $t_0$, stopping at the first halting configuration if there is one.

This determines a unique sequence of pairwise distinct times carrying the run from zero counters, up to and including its first halt or forever. Here a value $k$ is represented by moving $k$ successor steps from a zero element. The zero elements for the counters need not be the starting time. If the domain has $N$ elements, the machine halts in at most $N-1$ steps, even without condition 6.

## Depends on

- [The unary views encoding a counter-machine run](counter-machine-conditions-in-unary-views.md)
- [Interpreting a first-order language](../../../../Logic/model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md)
- [One step of a counter machine](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/counter-step.md): use two registers and identify all halted instruction positions with a single halt label.

## Proof depends on

- [A map to a smaller finite set has a collision](../../../../Combinatorics/elementary-enumeration/pigeonhole-principle/a-map-to-a-smaller-finite-set-has-a-collision.md)

## Expansion

Cancel equal numbers of predecessor steps to rule out repetitions. Apply the same argument to two representations of a counter value, allowing their starting elements to differ.

## Sources

Derived here from the nine conditions. For the reduction see James Bailey, Guozhu Dong and Anthony Widjaja To, *Logical Queries over Views: Decidability and Expressiveness*, arXiv:0803.2559v1, §5, proof of Theorem 5.1.
