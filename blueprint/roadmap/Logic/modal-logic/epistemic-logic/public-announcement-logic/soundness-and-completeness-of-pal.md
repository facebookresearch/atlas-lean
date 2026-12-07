# Soundness and completeness of public announcement logic

Fix a nonempty set of propositional letters and a finite nonempty set of agents of size $n$. The public announcement language consists of the [epistemic formulas](../formula.md) without $C_G$: letters, falsity $\bot$, implication, knowledge $K_a G$, and announcements $[F!]G$. Use [negation](../not.md) and [conjunction](../and.md) as abbreviations. The source takes negation and conjunction as primitive.

In an epistemic model $M = (W, R, V)$ with a nonempty world set and arbitrary accessibility relations $R_a$, $M,w \models [F!]G$ holds if $M,w \not\models F$ or $M[F!],w \models G$. The worlds of $M[F!]$ are $\{v \in W : M,v \models F\}$, and each $R_a$ and the valuation are restricted to those worlds. The restricted model is used only at worlds satisfying $F$, so it is nonempty whenever it is used.

For every formula $G$ of this language, $\mathrm{PAL}\vdash G$ in the [public announcement calculus over multi-agent K](pal-derivable.md) if and only if $M,w \models G$ for every such $M$ and every $w \in W$.

## Depends on

- [Epistemic models](../model.md)
- [Epistemic formulas](../formula.md)
- [Negation of epistemic formulas](../not.md)
- [Conjunction encoded with implication and falsity](../and.md)
- [Satisfaction in an epistemic model](../sat.md)
- [Theorems of public announcement logic](pal-derivable.md)

## Proof depends on

- [Soundness and completeness of multi-agent K](soundness-and-completeness-of-multi-agent-k.md)
- [Distribution axiom K](../valid-know-dist.md)
- [Reduction law for announced atoms](reduction-law-for-announced-atoms.md)
- [Reduction law for knowledge after an announcement](reduction-law-for-knowledge-after-an-announcement.md)

## Proof

The PAL Reduction Theorem gives a *provably* equivalent announcement-free formula, not just a [semantically equivalent one](announcement-elimination.md). To see how its reduction applies with primitive $\bot$ and implication, first derive postcondition congruence from the four schemes and announcement necessitation. The negation reduction applied to the encoded conjunction $G\land G = \neg(G\to\neg G)$, followed by the conjunction reduction, gives $\neg F\to[F!]G$. If $A\to B$ is a theorem, apply announcement necessitation to the theorem $\neg(A\land\neg B)$. The negation and conjunction reductions give $F\to([F!]A\to[F!]B)$, and the case $\neg F$ follows from $\neg F\to[F!]B$. Applying this derived implication rule in both directions gives congruence in the postcondition; no replacement rule is added to the calculus.

In the reduction, a postcondition $\bot$ can therefore be replaced by $p\land\neg p$ for a fixed letter $p$, and $A\to B$ by $\neg(A\land\neg B)$. At $[F!]G$, first reduce the strict subformula $G$ to an announcement-free equivalent. Express that postcondition with letters, negation, conjunction, and knowledge, and use the four schemes recursively on it. Any copies of $F$ now occur outside announcements and can be replaced by the announcement-free equivalent obtained by induction on $F$. Classical connectives and the normal modalities $K_a$ preserve provable equivalence, giving the claimed reduction.

For soundness, the axioms are valid and the rules preserve validity. In particular, announcement necessitation preserves validity because restrictions to the worlds of a true announcement are still nonempty models in the same class. If $G$ is valid, soundness of the provable equivalence makes its announcement-free reduction valid. Completeness of $K_n$ proves the reduction, hence the equivalence proves $G$ in PAL.

## Sources

- A. Baltag and B. Renne, "Dynamic Epistemic Logic", *Stanford Encyclopedia of Philosophy*, [§2.1](https://plato.stanford.edu/entries/dynamic-epistemic/#PublAnnoLogi): the announcement semantics, PAL Reduction Theorem, and PAL Soundness and Completeness; [Appendix A, “Kripke model”](https://plato.stanford.edu/entries/dynamic-epistemic/appendix-A-kripke.html#Def-Kripke) for the nonempty model and the source's Boolean conventions. The proof above spells out the change of Boolean primitives using the rules in §2.1.
- The Open Logic Project, *The Open Logic Text*, complete build, release 17052d6 (2026-11-30), §57.3, Definition 57.4, p. 802 (models), and §§57.7–57.8, Definition 57.11, pp. 807–808 (the language and satisfaction clause for announcements), <https://builds.openlogicproject.org/open-logic-complete.pdf>. The announcement clauses also appear in release 2e19d09: [language](https://github.com/OpenLogicProject/OpenLogic/blob/2e19d09/content/applied-modal-logic/epistemic-logic/public-announcement-logic-lang.tex) and [semantics](https://github.com/OpenLogicProject/OpenLogic/blob/2e19d09/content/applied-modal-logic/epistemic-logic/public-announcement-logic-semantics.tex).
