# Soundness and completeness of public announcement logic

Fix a nonempty set of propositional letters and a finite nonempty set of agents of size $n$. Extend the multi-agent language with announcements $[F!]G$, but not common knowledge. Write $[a]G$ for agent $a$'s knowledge operator. Conjunction and negation suffice for the Boolean connectives, with the others written as abbreviations.

In an epistemic model $M = (W, R, V)$ with a nonempty world set and arbitrary accessibility relations $R_a$, $M, w \models [F!]G$ holds if $M, w \not\models F$ or $M[F!], w \models G$. The worlds of $M[F!]$ are $\{v \in W : M, v \models F\}$, and each $R_a$ and the valuation are restricted to those worlds. The restricted model is only needed at worlds satisfying $F$, so it is nonempty whenever it is used.

Use the rules of multi-agent $K_n$ on the announcement language: substitution instances of classical propositional tautologies, distribution of $[a]$ over implication, modus ponens, and necessitation for each $[a]$ from theorems. Add the reduction schemes

- $[F!]p \leftrightarrow (F \to p)$ for propositional letters $p$;
- $[F!]\bigl(G \wedge H\bigr) \leftrightarrow ([F!]G \wedge [F!]H)$;
- $[F!]\neg G \leftrightarrow (F \to \neg [F!]G)$;
- $[F!][a]G \leftrightarrow (F \to [a][F!]G)$;
- $[F!][H!]J \leftrightarrow [(F \wedge [F!]H)!]J$,

and replacement of provable equivalents in formula contexts. Then a formula is a theorem of this system if and only if it holds at every world in every such epistemic model.

## Depends on

- [Epistemic models](../model.md)
- [Epistemic formulas](../formula.md)
- [Satisfaction in an epistemic model](../sat.md)

## Proof depends on

- [Soundness and completeness of multi-agent K](soundness-and-completeness-of-multi-agent-k.md)
- [Reduction law for announced atoms](reduction-law-for-announced-atoms.md)
- [Announcements distribute over implication](announcements-distribute-over-implication.md)
- [Reduction law for knowledge after an announcement](reduction-law-for-knowledge-after-an-announcement.md)
- [Composition of announcements](composition-of-announcements.md)

## Proof

Each rule preserves validity. For replacement in an announcement's precondition, equivalent preconditions retain the same worlds; for replacement in its postcondition, equivalence holds in the restricted model whenever the announcement is true.

For completeness, use replacement to eliminate announcements in the two operands of $[F!]G$ first. With an announcement-free postcondition, the first four reduction schemes remove the outer announcement by recursion on that postcondition. This gives a *provably* equivalent announcement-free formula, not only a [semantically equivalent one](announcement-elimination.md). Soundness makes the reduced formula valid whenever the original formula is valid; completeness of $K_n$ gives a derivation of the reduced formula, and the provable equivalence gives one of the original.

## Sources

- A. Baltag and B. Renne, "Dynamic Epistemic Logic", *Stanford Encyclopedia of Philosophy*, §2.1: the language and semantics of public announcement logic, the axiomatic theory PAL, the PAL Reduction Theorem, PAL Soundness and Completeness, and the composition scheme. <https://plato.stanford.edu/entries/dynamic-epistemic/#PublAnnoLogi>
- The Open Logic Project, *The Open Logic Text*, complete build, release 17052d6 (2026-11-30), §§57.7–57.8, Definition 57.11, pp. 807–808 (the language and satisfaction clause for announcements), <https://builds.openlogicproject.org/open-logic-complete.pdf>. The same clauses appear in release 2e19d09: [language](https://github.com/OpenLogicProject/OpenLogic/blob/2e19d09/content/applied-modal-logic/epistemic-logic/public-announcement-logic-lang.tex) and [semantics](https://github.com/OpenLogicProject/OpenLogic/blob/2e19d09/content/applied-modal-logic/epistemic-logic/public-announcement-logic-semantics.tex).
