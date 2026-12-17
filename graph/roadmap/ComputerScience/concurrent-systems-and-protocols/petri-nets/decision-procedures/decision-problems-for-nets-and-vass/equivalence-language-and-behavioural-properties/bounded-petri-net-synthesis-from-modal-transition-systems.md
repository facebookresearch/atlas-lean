# Bounded Petri net synthesis from modal transition systems is undecidable

Given a deterministic modal transition system, which specifies required (must) and allowed (may) behavior, it is undecidable whether some bounded Petri net has a reachability language that implements it. The same holds for synthesis of bounded Petri nets satisfying a formula of the conjunctive nu-calculus.

**Setting (Schlachter).** A Petri net $N = (P, \Sigma, F, M_0)$ has finite disjoint sets of places $P$ and transitions $\Sigma$ (each transition is its own label), arc weights $F : (P \times \Sigma) \cup (\Sigma \times P) \to \mathbb{N}$ and an initial marking $M_0 : P \to \mathbb{N}$; a transition fires when every input place holds at least as many tokens as its arc weight. $N$ is *bounded* if some $k$ bounds the number of tokens on every place in every reachable marking, and its language $L(N)$ is the set of firing sequences from $M_0$. A *modal transition system* $\mathcal{M} = (S, \Sigma, \to_\square, \to_\Diamond, s_0)$ has finitely many states, must arcs $\to_\square$ and may arcs $\to_\Diamond$ with $\to_\square \subseteq \to_\Diamond$; it is *deterministic* if its may-arc transition system is. A labeled transition system *implements* $\mathcal{M}$ if some relation containing the pair of initial states makes every must arc of $\mathcal{M}$ matched by a transition of the system with the same label and every transition of the system matched by a may arc of $\mathcal{M}$ with the same label, between related states. A prefix-closed language $L$ implements $\mathcal{M}$, written $L \models \mathcal{M}$, if some finite deterministic labeled transition system with language $L$ implements it (Definitions 1 and 26 of the source). The *conjunctive nu-calculus* has formulas built from $\mathit{true}$, variables, $\to_a$ ("$a$ is enabled"), $\not\to_a$ ("$a$ is disabled"), $[a]\beta$, $\beta_1 \wedge \beta_2$ and greatest fixed points $\nu X.\beta$, evaluated on prefix-closed languages; a Petri net satisfies a closed formula if its language does at the empty word.

**Theorem (Schlachter).**

1. It is undecidable whether there exists a bounded Petri net, over a fixed set of six transitions, satisfying a given closed formula of the conjunctive nu-calculus.
2. Given a deterministic modal transition system $\mathcal{M}$, it is undecidable whether there exists a bounded Petri net $N$ with $L(N) \models \mathcal{M}$.

## Depends on


- [Place/transition Petri nets](../../../place-transition-petri-nets.md)
- [Boundedness and safeness of Petri nets](../../../boundedness-and-safeness.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [The conjunctive nu-calculus on prefix-closed languages](conjunctive-nu-calculus.md)

## Proof depends on


- [Two-counter machines are universal](../../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Two-counter halting reduces to bounded execution](two-counter-halting-to-bounded-execution.md)
- [The two-counter simulation net](bounded-counter-simulation-net.md)
- [The reachability-graph constraint formula for counter simulation](counter-simulation-graph-formula.md)

## Expansion

The halting-to-bounded-execution reduction and two-counter universality give undecidability of bounded execution. The simulation-net page gives the six-transition construction. The simulation argument also needs its firing rules for increments, decrements, and zero tests (Lemma 6), the instruction equations and greatest-fixed-point construction of $\Phi_C$ (Definition 7), and the proof that $N_{\mathrm{sim}}(b_0,b_1)\models\Phi_C$ exactly when the execution stays within $(b_0,b_1)$ (Lemma 10). Quantifying over the bounds gives Corollary 11.

The constraint page defines $\Phi_{N_{\mathrm{sim}}}$. Its graph characterization needs the auxiliary results on transition effects, swapping, decrement enabling, independent increments, reachable markings, and zero tests (Lemmas 12–23 and Definition 20), and the label-preserving reachability-graph isomorphism for bounded nets satisfying the constraint (Lemma 24). The reverse direction used in Theorem 25 needs satisfaction of the constraint by each simulation net with both bounds positive; Lemma 10 permits increasing any zero bound before using that direction. The synthesis reduction combines the constraint with $\Phi_C$ and uses the fact that isomorphic reachability graphs have the same firing language.

The modal-transition-system result uses the effective correspondence between closed conjunctive $\nu$-calculus formulas and modal specifications, cited by Schlachter, and the effective translations between modal specifications and deterministic modal transition systems in Section 5, with satisfaction preserved on bounded-net firing languages.

## Sources

- Uli Schlachter, "Bounded Petri Net Synthesis from Modal Transition Systems is Undecidable", 27th International Conference on Concurrency Theory (CONCUR 2016), LIPIcs 59, Article 15, 2016, <https://doi.org/10.4230/LIPIcs.CONCUR.2016.15>; Definitions 1–3, 5 and 26, Corollary 11, Theorem 25 and Theorem 30 (main statement), read in the open-access copy at <https://drops.dagstuhl.de/storage/00lipics/lipics-vol059-concur2016/LIPIcs.CONCUR.2016.15/LIPIcs.CONCUR.2016.15.pdf>.
