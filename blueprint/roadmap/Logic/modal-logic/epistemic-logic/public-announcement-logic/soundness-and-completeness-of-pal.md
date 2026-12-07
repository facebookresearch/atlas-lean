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

The PAL Reduction Theorem gives a *provably* equivalent announcement-free formula, not just a [semantically equivalent one](announcement-elimination.md). The Equivalence Substitution Rule, admissible in PAL, says that if $\mathrm{PAL}\vdash A\leftrightarrow B$, then $\mathrm{PAL}\vdash E(p/A)\leftrightarrow E(p/B)$, where $E(p/A)$ replaces every occurrence of the letter $p$ in $E$ by $A$.

For the substitution step, take the context $E=[F!]q$, where $q$ is a letter not occurring in $F$ and is distinct from the letter $p$ used below to express falsity. Whenever such a $q$ exists, substitution turns a provable $X\leftrightarrow Y$ into a provable $[F!]X\leftrightarrow[F!]Y$. An infinite letter set always supplies such a $q$, since each formula contains only finitely many letters.

Under that condition, the rule lets us replace the postcondition $\bot$ by $p\land\neg p$ and $A\to B$ by $\neg(A\land\neg B)$. At $[F!]G$, use the same instance to replace the strict subformula $G$ by its announcement-free equivalent from the induction. Express that postcondition with letters, negation, conjunction, and knowledge, and use the four schemes recursively on it. Any copies of $F$ now occur outside announcements and can be replaced by the announcement-free equivalent obtained by induction on $F$. Classical connectives and the normal modalities $K_a$ preserve provable equivalence.

For soundness, the axioms are valid and the rules preserve validity. In particular, announcement necessitation preserves validity because restrictions to the worlds of a true announcement are still nonempty models in the same class. If $G$ is valid, soundness of the provable equivalence makes its announcement-free reduction valid. Completeness of $K_n$ proves the reduction, hence the equivalence proves $G$ in PAL.

## Sources

- A. Baltag and B. Renne, "Dynamic Epistemic Logic", *Stanford Encyclopedia of Philosophy*, [§2.1](https://plato.stanford.edu/entries/dynamic-epistemic/#PublAnnoLogi): the announcement semantics, PAL Reduction Theorem, and PAL Soundness and Completeness; [Appendix A, “Kripke model”](https://plato.stanford.edu/entries/dynamic-epistemic/appendix-A-kripke.html#Def-Kripke) for the nonempty model and the source's Boolean conventions; [Appendix E, §1, “Schematic validity”](https://plato.stanford.edu/entries/dynamic-epistemic/appendix-E-PAL.html#Pub-Tautology) for the admissible Equivalence Substitution Rule, credited there to van Ditmarsch, van der Hoek and Kooi (2007). The reduction sketch uses that rule for the primitive falsity and implication cases when a spare letter is available in the announcement context.
- The Open Logic Project, *The Open Logic Text*, complete build, release 17052d6 (2026-11-30), §57.3, Definition 57.4, p. 802 (models), and §§57.7–57.8, Definition 57.11, pp. 807–808 (the language and satisfaction clause for announcements), <https://builds.openlogicproject.org/open-logic-complete.pdf>. The announcement clauses also appear in release 2e19d09: [language](https://github.com/OpenLogicProject/OpenLogic/blob/2e19d09/content/applied-modal-logic/epistemic-logic/public-announcement-logic-lang.tex) and [semantics](https://github.com/OpenLogicProject/OpenLogic/blob/2e19d09/content/applied-modal-logic/epistemic-logic/public-announcement-logic-semantics.tex).
