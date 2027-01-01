# A finite chain model of a halting run

Let a deterministic two-counter machine with finite control set $Q$ first halt at step $T$ from zero counters. Write its successive configurations as $(q_i,m_i,n_i)$ for $0\le i\le T$.

There is a model of conditions 1 to 9 on exactly $T+1+|Q|$ elements. Take distinct times $t_0,\ldots,t_T$ and disjoint state representatives $s_q$, one for each $q\in Q$. Use just the successor edges $t_i\to t_{i+1}$ for $i<T$, mark $t_0$ as the only zero and $t_T$ as the only last element, and interpret each state predicate by its representative alone. The configuration relation consists exactly of

$$
(t_i,s_{q_i},t_{m_i},t_{n_i})\qquad(0\le i\le T).
$$

## Depends on

- [The unary views encoding a counter-machine run](counter-machine-conditions-in-unary-views.md)
- [Interpreting a first-order language](../../../../Logic/model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md)
- [One step of a counter machine](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/counter-step.md): use two registers and identify all halted instruction positions with a single halt label.

## Proof depends on

None.

## Expansion

Induct on $i$ to bound both counter values by $i$ and check the successor conditions when $T=0$, so that the same time is both zero and last.

## Sources

Derived here from the nine conditions. For the reduction see James Bailey, Guozhu Dong and Anthony Widjaja To, *Logical Queries over Views: Decidability and Expressiveness*, arXiv:0803.2559v1, §5, proof of Theorem 5.1.
