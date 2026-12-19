# Two initial markings for the counter simulation net

For a program in the semi-simulation construction, retain its counter places and make two copies of the control places, $Q_i^0$ and $Q_i^1$. Include all the semi-simulation transitions within each copy, sharing $C_1,C_2$ between them.

For every test at $i$ of counter $j$ with zero target $k$, add the following transition for each $b\in\{0,1\}$:

$$
Q_i^b+C_j\xrightarrow{\mathrm{zer}} Q_k^{1-b}+C_j.
$$

Add just one further transition, $Q_n^0\xrightarrow{\mathrm{hlt}}\varnothing$, consuming a control token and producing nothing. All arcs have weight one. The two marked nets differ only in their start: the sole initial token is on $Q_1^0$ in the first and $Q_1^1$ in the second.

For their pair code, order the letters as $\mathrm{inc},\mathrm{dec},\mathrm{zer},\mathrm{hlt}$ and the places as $C_1,C_2$, then the control places by copy and within each copy by instruction. List transitions by instruction, then by source copy. At a test list the decrement, the within-copy zero move and the change-of-copy zero move in that order.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Semi-simulation of a two-counter machine by a Petri net](counter-semi-simulation.md)
- [Pairs of labelled ordinary Petri nets](labelled-net-pairs.md)
- [Place/transition Petri nets](../../../../place-transition-petri-nets.md)

## Proof depends on

None.

## Sources

- Antonín Kučera and Petr Jančar, [*Equivalence-Checking on Infinite-State Systems: Techniques and Results*](https://arxiv.org/pdf/cs/0505025v1), arXiv:cs/0505025v1 (2005), whose first page states that the paper was accepted on 10 May 2005 to appear in *Theory and Practice of Logic Programming* (read 19 December 2026), §2.2, p. 8, and §3.3.1, Example 4, pp. 24–25, Figure 6 and the final transition below it (copies, shared counters, transitions and initial markings). The order fixes indices for the input code.
