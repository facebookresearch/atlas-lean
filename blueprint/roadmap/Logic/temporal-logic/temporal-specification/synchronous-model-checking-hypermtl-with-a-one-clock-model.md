# Synchronous model checking of HyperMTL is undecidable already for one-clock models

In the synchronous semantics of HyperMTL, where quantified traces must have their events at the same times, model checking a timed automaton against a closed formula with one quantifier alternation remains undecidable. This holds already for a model with a single clock and an untimed quantifier-free part.

**Setting.** Use the synchronous mode of the [finite timed HyperMTL model-checking judgment](finite-timed-hypermtl-model-checking.md). Each newly quantified trace must have exactly the event timestamps of every trace already assigned. The quantifier-free part is *untimed* when all its temporal intervals are $[0,\infty)$. A one-clock automaton is *non-singular* when every guard is non-singular; it is *reset-on-testing* when each transition with a nontrivial guard resets the clock.

**Theorem (Ho, Zhou and Jones).** In the synchronous semantics, model checking is undecidable both for closed $\exists^*\forall^*$-HyperMTL formulas and for closed $\forall^*\exists^*$-HyperMTL formulas (Theorem 12 of the source). For the $\exists^*\forall^*$ fragment the proof uses a timed automaton with one clock, which is non-singular and reset-on-testing, and a formula $\exists\pi_a\,\forall\pi_b\,\forall\pi_c\,\psi$ with $\psi$ untimed.

## Remarks

*Restrictions established by the proof.*
- The model uses a single clock with the guards $x\ge1$, $x\le1$, $x>1$ and $x<1$, each on a transition that resets the clock, and silent self-loops.
- The specification is an untimed LTL formula over three trace variables with prefix $\exists\forall\forall$.

The source's own summary (Table 1) classifies this model as non-singular and reset-on-testing. The prefix $\exists\forall$ is not covered: the source states that the asynchronous reduction can be made to work in the synchronous semantics "if the model has one clock and an extra trace quantifier is allowed".

*Commentary, not part of this target.* Section 5 of the source remarks, without a numbered result or proof, that one alternation can be decidable in the synchronous semantics in some restricted cases:
- An untimed model with $\forall\pi_a\,\exists\pi_b\,\exists\pi_c\,\psi$, where $\psi$ translates into a one-clock timed automaton, reduces to universality of one-clock timed automata. That problem is decidable but non-primitive recursive (Abdulla, Deneux, Ouaknine, Quaas and Worrell).
- A one-clock model with $\exists\pi_a\,\forall\pi_b\,\psi$ and $\psi$ untimed reduces to language inclusion between one-clock timed automata.

These remarks are not targets here and are not strengthened into theorems. The untimed-model case with a metric-interval-automaton specification is treated on [Synchronous model checking of HyperMTL with an untimed model and a metric-interval-automaton specification](synchronous-model-checking-hypermtl-with-an-untimed-model.md). Satisfiability is a different problem: for HyperMTL it is decidable for formulas without a $\forall\exists$ pattern (Theorem 9; its $\exists^*\forall^*$ case is argued for the asynchronous semantics, Lemma 7).

## Depends on

- [Model checking a finite timed automaton against HyperMTL](finite-timed-hypermtl-model-checking.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

**Reduction.** The proof again reduces halting for deterministic channel machines (Brand and Zafiropulo). It adapts the construction in the proof of [the asynchronous theorem](model-checking-hypermtl-with-a-quantifier.md), not the theorem itself: the timing that the asynchronous specification expressed with history operators is moved into a one-clock model.

**The model.** The model $\mathcal A'$ keeps the channel-machine part and adds four probe paths $p^i$ then $q^i$, for $i=1,\dots,4$. Each resets the clock $x$ at $p^i$ and tests $x\ge1$, $x\le1$, $x>1$ or $x<1$ at $q^i$. It drops the read-marker path and adds silent self-loops, so that probes can synchronise with the events of a candidate computation. In the synchronous semantics the two universally quantified traces $\pi_b$ and $\pi_c$ share their event times. A probe of kind $x\ge1$ and a probe of kind $x\le1$ that start and end at common events therefore pin a delay of exactly one time unit. Probes of kinds $x>1$ and $x<1$ rule out reads or writes not matched at distance one.

**The formula.** The untimed quantifier-free part $\psi'_1\wedge\dots\wedge\psi'_9$ uses these probes to force:
- every read $m?$ to be preceded by a write $m!$ exactly one time unit earlier;
- every write $m!$ to be followed by a read $m?$ exactly one time unit later, up to the silent events at the end of the computation.

As before, $\mathcal S$ halts iff the model satisfies $\exists\pi_a\,\forall\pi_b\,\forall\pi_c\,\bigwedge_i\psi'_i$.

**Missing steps and prerequisites.**
- *Halting for channel machines.* Its undecidability has no page yet; it is a named missing prerequisite.
- *The $\forall^*\exists^*$ case.* The source states both prefix directions. Its displayed reduction uses an existential-first prefix; specify the dual construction or a polarity-transfer lemma for the stated semantics rather than assuming it.
- *Correctness of $\psi'_1,\dots,\psi'_9$.* The source lists the nine conjuncts and states their roles in one paragraph without a detailed correctness proof.

## Sources

- H.-M. Ho, R. Zhou and T. M. Jones, "On verifying timed hyperproperties", TIME 2019, LIPIcs 147, paper 20, doi:[10.4230/LIPIcs.TIME.2019.20](https://doi.org/10.4230/LIPIcs.TIME.2019.20). Read in arXiv:1812.10005v1 ([arXiv](https://arxiv.org/abs/1812.10005v1)), whose numbering is used:
  - Section 2 (synchronous semantics and Lemma 3, pp. 6–7);
  - the sentence before Theorem 12, Theorem 12 and its proof (p. 11);
  - Section 5, "One clock + one alternation" (pp. 12–13) and Table 1 (p. 14), for the commentary;
  - Theorem 9 (p. 8).
- H.-M. Ho, R. Zhou and T. M. Jones, "Timed hyperproperties", *Information and Computation* 280, article 104639, 2021, doi:[10.1016/j.ic.2020.104639](https://doi.org/10.1016/j.ic.2020.104639), the journal version (not compared).
