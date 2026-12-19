# Semi-simulation of a two-counter machine by a Petri net

Consider a deterministic two-register Minsky program with instructions $1,\ldots,n$, where $n\ge 1$. Start at $1$ with both counters zero and halt on entering $n$. Each $i<n$ either increments counter $j\in\{1,2\}$ and jumps to $k$, or tests counter $j$, jumping to $k$ unchanged at zero and otherwise decrementing it and jumping to $l$. All targets belong to $\{1,\ldots,n\}$.

For the halting problem use the same binary sentinel and unary fields as for net pairs. Write $n$ followed in order by the records $(0,j,k)$ for increments or $(1,j,k,l)$ for tests, one per $i<n$. There is no record for $n$. The halting set consists of just the valid codes of programs that halt. The number zero, codes with out-of-range fields, incomplete records and codes with extra data are invalid.

The semi-simulation has places $C_1,C_2$ for counter contents and $Q_1,\ldots,Q_n$ for control. Only $Q_1$ starts marked, with one token. Each arrow below specifies one transition by its input and output places, all with weight one. There are no other arcs or transitions.

- An increment gives $Q_i\xrightarrow{\mathrm{inc}} Q_k+C_j$.
- A test gives $Q_i+C_j\xrightarrow{\mathrm{dec}}Q_l$ and $Q_i\xrightarrow{\mathrm{zer}}Q_k$. The latter has no condition on $C_j$, even when that place holds tokens.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Place/transition Petri nets](../../../../place-transition-petri-nets.md)
- [Pairs of labelled ordinary Petri nets](labelled-net-pairs.md)

## Proof depends on

None.

## Sources

- Javier Esparza and Mogens Nielsen, [*Decidability Issues for Petri Nets: a survey*](https://arxiv.org/pdf/2411.01592v1), arXiv:2411.01592v1 (2024), §4, PDF pp. 9–10 (semi-simulation with an unchecked zero branch).
- Antonín Kučera and Petr Jančar, [*Equivalence-Checking on Infinite-State Systems: Techniques and Results*](https://arxiv.org/pdf/cs/0505025v1), arXiv:cs/0505025v1 (2005), whose first page states that the paper was accepted on 10 May 2005 to appear in *Theory and Practice of Logic Programming* (read 19 December 2026), §2.2, p. 8, and §3.3.1, Example 4, pp. 24–25, Figure 6 (instruction forms and the transitions within the unprimed copy).
- Sougata Bose, David Purser and Patrick Totzke, [*History-Deterministic Vector Addition Systems*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol279-concur2023/LIPIcs.CONCUR.2023.18/LIPIcs.CONCUR.2023.18.pdf), CONCUR 2023, LIPIcs 279, §5, Definition 12 and the paragraph before Lemma 13, p. 18:10 (two counters and zero-start termination). The record format here encodes the instruction list.
