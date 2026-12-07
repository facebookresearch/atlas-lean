# Theorems of public announcement logic

Fix a nonempty set of propositional letters and a finite nonempty set of agents of size $n$. The language consists of the epistemic formulas without the common-knowledge constructor: letters, falsity $\bot$, implication, knowledge $K_a G$ for each agent $a$, and announcements $[F!]G$. Write $\neg G$ for $G\to\bot$, $G\land H$ for $\neg(G\to\neg H)$, and $G\leftrightarrow H$ for $(G\to H)\land(H\to G)$.

The theorems of public announcement logic over $K_n$ form the least set of formulas of this language containing all substitution instances of classical propositional tautologies, the distribution schemes $K_a(G\to H)\to(K_aG\to K_aH)$ for each $a$, and the four announcement reduction schemes:

- $[F!]p\leftrightarrow(F\to p)$ for each propositional letter $p$;
- $[F!](G\land H)\leftrightarrow([F!]G\land[F!]H)$;
- $[F!]\neg G\leftrightarrow(F\to\neg[F!]G)$;
- $[F!]K_a G\leftrightarrow(F\to K_a([F!]G))$ for each $a$.

The set is closed under modus ponens, knowledge necessitation (from a theorem $G$, infer $K_a G$ for each $a$), and announcement necessitation (from a theorem $G$, infer $[F!]G$ for every formula $F$). Apart from the letter $p$ in the first reduction scheme, the formula variables in the schemes and rules range over the full announcement language. Write $\mathrm{PAL}\vdash G$ for membership in this set.

## Depends on

- [Epistemic formulas](../formula.md)
- [Negation of epistemic formulas](../not.md)
- [Conjunction encoded with implication and falsity](../and.md)

## Proof depends on

None.

## Sources

- A. Baltag and B. Renne, "Dynamic Epistemic Logic", *Stanford Encyclopedia of Philosophy*, [§2.1, “The axiomatic theory PAL”](https://plato.stanford.edu/entries/dynamic-epistemic/#PAL-theory), and [Appendix D, “Normal modal logic”](https://plato.stanford.edu/entries/dynamic-epistemic/appendix-D-normal-ML.html), specialized to multi-modal K. The source takes negation and conjunction as primitive and writes $[a]G$ for $K_a G$. [Appendix E, §1, “Schematic validity”](https://plato.stanford.edu/entries/dynamic-epistemic/appendix-E-PAL.html#Pub-Tautology) distinguishes formula metavariables from the letter in the first reduction scheme.
