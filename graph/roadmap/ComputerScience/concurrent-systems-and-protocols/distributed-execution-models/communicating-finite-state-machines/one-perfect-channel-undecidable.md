# Control-state reachability with one perfect FIFO channel is undecidable

No multi-stack Turing machine decides the one-channel restriction of
Reach-CFSM. The machine description and the target control state are both
inputs. The single channel starts empty, and a visit to the target counts
regardless of the word in the channel at that visit.

## Depends on

- [Control-state reachability with perfect FIFO channels](perfect-channel-reachability.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Parosh Aziz Abdulla, Christel Baier, S. Purushothaman Iyer and Bengt Jonsson, *Simulating perfect channels with probabilistic lossy channels*, Information and Computation 197 (2005), 22–40. [Authors’ manuscript, 7 June 2004](https://www.it.uu.se/research/docs/fm/apv/publications/files/plcs_detailed.ps), §2, Theorem 2 and the first item of the following remark, pp. 4–5, for the control-state problem with one channel. The paper states Theorem 2 as well known, with only the idea of its proof, and cites D. Brand and P. Zafiropulo, [*On Communicating Finite-State Machines*](https://doi.org/10.1145/322374.322380), *Journal of the ACM* 30(2), 1983, pp. 323–342 (not read; unverified).
- Benedikt Bollig, Alain Finkel and Amrita Suresh, *Bounded Reachability Problems are Decidable in FIFO Machines*, Logical Methods in Computer Science 18(1), article 19 (2022), [journal text on arXiv, v4](https://arxiv.org/pdf/2105.06723v4), Definition 2.2 and semantics, pp. 19:4–5, and the proof of Theorem 3.1, pp. 19:6–7, Figures 2–3, for the one-channel simulation of two counters at the original control states.
