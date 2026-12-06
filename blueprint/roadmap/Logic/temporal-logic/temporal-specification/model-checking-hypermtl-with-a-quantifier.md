# Asynchronous model checking of HyperMTL with a quantifier alternation is undecidable

For HyperMTL, the extension of metric temporal logic by quantifiers over timed traces, deciding whether the timed language of a timed automaton satisfies a closed formula with one quantifier alternation is undecidable in the asynchronous semantics.

**Setting.** Use the asynchronous mode of the [finite timed HyperMTL model-checking judgment](finite-timed-hypermtl-model-checking.md). The quantifiers range over all traces accepted by the input automaton; a universally quantified trace need not share timestamps with a previously chosen trace.

**Theorem (Ho, Zhou and Jones).** In the asynchronous semantics, model checking is undecidable both for closed $\exists^*\forall^*$-HyperMTL formulas and for closed $\forall^*\exists^*$-HyperMTL formulas: no algorithm decides, given a timed automaton $\mathcal A$ and a closed formula $\phi$ of the fragment, whether $[\![\mathcal A]\!]$ satisfies $\phi$ (Theorem 11 of the source).

## Remarks

*Restrictions from the proof.* They come from the proof in the source, the second only as a sketch and the one-clock translation by citation, and are not part of the numbered theorem. For the $\exists^*\forall^*$ fragment the reduction uses the fixed prefix $\exists\pi_a\,\forall\pi_b$, in either of two placements of the timing:
- The model is a deterministic untimed finite automaton, and the quantifier-free part is a deterministic specification translatable into a deterministic timed automaton with one clock.
- The timing is moved into the model, and the quantifier-free part is untimed; the source only sketches this in the last paragraph of the proof.

The text before Theorem 11 summarises this as undecidability even when model and specification are both deterministic and only one of them uses a single clock. The theorem does not claim more than the two fragments. The source's motivating examples (an AND gate, noninterference) are illustrations, not restrictions of the theorem.

*Commentary, not part of this target.*
- Model checking is decidable without quantifier alternation (Theorem 10 of the source).
- It is decidable when both the model and the specification are untimed (Proposition 13); so the reduction needs timing in the model or in the specification.
- It is decidable for full HyperMTL when the time domain is $[0,N)$ for a given positive integer $N$ (Proposition 16).
- Satisfiability is a different problem: it is decidable for formulas without a $\forall\exists$ pattern and undecidable for $\forall\exists$-HyperMTL (Lemma 8 and Theorem 9).
- The synchronous semantics is treated on [Synchronous model checking of HyperMTL is undecidable already for one-clock models](synchronous-model-checking-hypermtl-with-a-one-clock-model.md) and [Synchronous model checking of HyperMTL with an untimed model and a metric-interval-automaton specification](synchronous-model-checking-hypermtl-with-an-untimed-model.md).

## Depends on

- [Model checking a finite timed automaton against HyperMTL](finite-timed-hypermtl-model-checking.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

No proof prerequisite is linked yet. The reduction uses undecidability of halting for deterministic channel machines; see the missing prerequisites below.

## Expansion

**Reduction.** The proof reduces the halting problem for deterministic channel machines, which is undecidable (Brand and Zafiropulo). Such a machine is a finite automaton with one unbounded FIFO channel; its transitions write ($m!$) or read ($m?$) a message, and writes are deterministic. A computation halts when it reaches the halting location. The reduction maps a channel machine $\mathcal S$ to a deterministic untimed finite automaton $\mathcal A$ and a formula $\phi=\exists\pi_a\,\forall\pi_b\,(\psi_1\wedge\psi_2\wedge\psi_3\wedge\psi_4)$ such that $\mathcal S$ halts iff $[\![\mathcal A]\!]$ satisfies $\phi$.

**The model.** $\mathcal A$ follows the transition graph of $\mathcal S$ and accepts three kinds of traces:
1. sequences of reads and writes that respect the transitions, though not necessarily the channel contents, from a begin marker to the halting location;
2. a single read marker;
3. a two-event probe $p^1$ then $q^1$.

**The formula.**
- $\psi_1$ makes $\pi_a$ a trace of the first kind.
- The universally quantified $\pi_b$ then ranges over markers and probes. Through history subformulas with intervals $\ge1$, $=1$ and $<1$:
  - $\psi_2$ forces every read in $\pi_a$ at least one time unit after the begin marker;
  - $\psi_3$ forces each read $m?$ to be preceded by a write $m!$ exactly one time unit earlier;
  - $\psi_4$ forces each write $m!$ to be followed by a read $m?$ exactly one time unit later, unless the halting location comes first.

Together these encode the FIFO channel by timestamps, so an accepted $\pi_a$ is a halting computation.

**Missing steps and prerequisites.**
- *Halting for channel machines.* The required result is undecidability of reaching the designated halting location, from the initial location with an empty reliable FIFO channel and with arbitrary final channel contents. This prerequisite is not linked.
- *The $\forall^*\exists^*$ case.* The source states it without a separate argument. With the source's pointwise negation, a negated proposition, like the proposition itself, fails at a time where the trace has no event. So negating the quantifier-free part of the $\exists\forall$ formula does not by itself give a formula with the complementary model-checking answer. A dual construction or a negation lemma is needed.
- *Deterministic one-clock specification.* The restricted form in the remarks additionally needs the translation of the history-only past fragment into deterministic timed automata (Doyen, Geeraerts, Raskin and Reichert), cited but not proved in the source.

## Sources

- H.-M. Ho, R. Zhou and T. M. Jones, "On verifying timed hyperproperties", in *26th International Symposium on Temporal Representation and Reasoning (TIME 2019)*, Leibniz International Proceedings in Informatics 147, paper 20, 2019, doi:[10.4230/LIPIcs.TIME.2019.20](https://doi.org/10.4230/LIPIcs.TIME.2019.20). Read in arXiv:1812.10005v1 ([arXiv](https://arxiv.org/abs/1812.10005v1)), whose numbering is used:
  - Section 2 (timed words, timed automata, MTL, HyperMTL, the asynchronous semantics and the model-checking problem, pp. 3–7);
  - Theorem 11 and its proof (pp. 9–11), with the text before it (p. 9);
  - Theorem 10 (p. 8), Proposition 13 (p. 12), Proposition 16 (p. 15), Lemma 8 and Theorem 9 (p. 8) for the commentary.
- H.-M. Ho, R. Zhou and T. M. Jones, "Timed hyperproperties", *Information and Computation* 280, article 104639, 2021, doi:[10.1016/j.ic.2020.104639](https://doi.org/10.1016/j.ic.2020.104639), the journal version (not compared).
