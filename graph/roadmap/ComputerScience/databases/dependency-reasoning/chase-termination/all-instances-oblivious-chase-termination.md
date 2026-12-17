# All-instances termination of the oblivious chase is undecidable

No algorithm decides, for a finite set of single-head tuple-generating dependencies over a ternary signature, whether the oblivious chase terminates on every finite database instance.

**Theorem.** The all-instances termination problem of the [oblivious chase](oblivious-and-semi-oblivious-chase.md) (given a program $\mathcal T$, does the $\mathcal T$-chase terminate on every finite database instance $D$?) is undecidable, and r.e.-hard, already for programs consisting of single-head TGDs over ternary signatures (Theorem 1 of the source).

## Depends on

- [Oblivious and semi-oblivious chase termination](oblivious-and-semi-oblivious-chase.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on


- [One critical instance suffices for oblivious chase termination](oblivious-chase-critical-instance.md)
- [Deterministic three-counter machines with an unread step counter](three-counter-machine-model.md)
- [The third counter is bounded exactly when the machine halts](third-counter-halting-criterion.md)
- [Residue-class multipliers encode three-counter machine steps](three-counter-conway-encoding.md)

## Expansion

The [critical-instance lemma](oblivious-chase-critical-instance.md) reduces oblivious termination on all finite instances to termination on $D_\Sigma$. Give the recognizer that simulates the chase on $D_\Sigma$ and accepts at saturation, and combine its upper bound with the r.e.-hardness reduction to obtain r.e.-completeness. Account separately for the corresponding critical-instance argument for the semi-oblivious chase.

The source problem is halting for the [three-counter machine model](three-counter-machine-model.md) from its designated initial state with all counters zero. Its undecidability is asserted in Section 3.2; it needs its own justification. The [third-counter criterion](third-counter-halting-criterion.md) and the [residue-class encoding](three-counter-conway-encoding.md) provide the ingredients for the orbit argument: establish that the orbit of $2$ under the encoded transitions is bounded exactly when the machine halts.

For the chase reduction, specify the rules of $\mathcal T_M$ and establish the path and simulation invariants of Appendix A, Lemmas 10–11. Each element uses Datalog rules to simulate the orbit on the path back to the database. Its only way to generate a successor is to reach an input fact for a predicate that no rule derives. A bounded orbit cannot reach that fact from sufficiently far away; an unbounded orbit lets every element reach it. These are the two directions of Lemma 6, giving an unbounded chase on $D_{\Sigma_M}$ exactly when the machine does not halt. Justify why the same reduction works for the semi-oblivious chase.

For the standard chase, account for both directions of the adaptation in Section 3.5: termination on every path from every finite instance in the bounded case, and a nonterminating path from a suitable finite instance in the unbounded case. The source also points to an earlier reduction by Grahne and Onet for this consequence. For binary signatures, account for the arena construction and encoding behind Theorem 2: it proves EXPSPACE-hardness for single-head oblivious chase termination and leaves decidability open. Separately, account for the splitting construction in Theorem 16 of the arXiv appendix, absent from the conference paper: it proves undecidability for multi-head binary TGDs under the semi-oblivious chase, not under the oblivious chase.

## Sources

- Tomasz Gogacz and Jerzy Marcinkowski, "All-Instances Termination of Chase is Undecidable", in *Automata, Languages, and Programming (ICALP 2014), Part II*, Lecture Notes in Computer Science 8573, Springer, 2014, pp. 293–304, <https://doi.org/10.1007/978-3-662-43951-7_25>; read as arXiv:1401.4840v2, <https://arxiv.org/abs/1401.4840v2>: Theorem 1, its proof in Section 3, Subsection 3.5 on the standard chase, Theorem 2 and Appendix D of that version.
