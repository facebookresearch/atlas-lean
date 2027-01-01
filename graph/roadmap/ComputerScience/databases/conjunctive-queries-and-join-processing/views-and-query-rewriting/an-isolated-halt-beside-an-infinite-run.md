# An isolated halt beside an infinite run

Let a deterministic two-counter machine with a halt label $h$ run forever from zero counters, with configurations $(q_i,m_i,n_i)$ for $i\in\mathbb N$. There is a countably infinite model of conditions 1 to 9 in which no time reachable from a zero element carries a halting configuration.

Take disjoint elements $t_i$ for times, $s_q$ for the finitely many control labels, and one further element $u$. Use exactly the edges $t_i\to t_{i+1}$, take $\mathit{zero}=\{t_0\}$ and $\mathit{last}=\{u\}$, and interpret each state predicate by its representative alone. Use as configuration tuples precisely

$$
(t_i,s_{q_i},t_{m_i},t_{n_i})\quad(i\in\mathbb N),\qquad (u,s_h,t_0,t_0).
$$

## Depends on

- [The unary views encoding a counter-machine run](counter-machine-conditions-in-unary-views.md)
- [Interpreting a first-order language](../../../../Logic/model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md)
- [One step of a counter machine](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/counter-step.md): use two registers and identify all halted instruction positions with a single halt label.

## Proof depends on

None.

## Expansion

Check which elements condition 3 quantifies over. In particular, the isolated time $u$ neither occurs in a successor edge nor has a nonhalting configuration.

## Sources

Derived here from the nine conditions. For the reduction see James Bailey, Guozhu Dong and Anthony Widjaja To, *Logical Queries over Views: Decidability and Expressiveness*, arXiv:0803.2559v1, §5, proof of Theorem 5.1.
