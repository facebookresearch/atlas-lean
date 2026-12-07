# Soundness and completeness of multi-agent K

Fix a finite nonempty set of agents of size $n$ and a nonempty set of propositional letters. Take the fragment of [epistemic formulas](../formula.md) built from letters, falsity $\bot$, implication, and the knowledge operators $K_a$, with no announcements or common knowledge. Fagin et al. and Baltag–Renne instead take negation and conjunction as their primitive Boolean connectives. The Hilbert system $K_n$ consists of all substitution instances of classical propositional tautologies and the distribution schema

$$
K_a(\varphi \to \psi) \to (K_a\varphi \to K_a\psi)
$$

for each $a$, with modus ponens and necessitation (from a theorem $\varphi$ infer $K_a\varphi$ for any $a$). There are no additional axioms about any $K_a$ or about interactions between agents.

For every formula $\varphi$ of this fragment, $K_n \vdash \varphi$ if and only if $M,w \models \varphi$ at every world $w$ of every epistemic model $M$ over the fixed letters and agents. The world set is nonempty and each $R_a$ is an arbitrary binary relation; in particular it need not be an equivalence relation.

## Depends on

- [Epistemic formulas](../formula.md)
- [Epistemic models](../model.md)
- [Satisfaction in an epistemic model](../sat.md)

## Proof depends on

- [Distribution axiom K](../valid-know-dist.md)

## Expansion

State the Hilbert derivability relation on this fragment separately. For completeness, state the extension of a consistent set to a maximal consistent one and the canonical epistemic model on those sets, with $X R_a Y$ exactly when $\{\varphi : K_a\varphi \in X\} \subseteq Y$ and each letter true at $X$ exactly when it belongs to $X$. Link the truth lemma for that model, including the existence of an $a$-successor falsifying $\varphi$ whenever $K_a\varphi \notin X$.

## Sources

- R. Fagin, J. Y. Halpern, Y. Moses and M. Y. Vardi, *Reasoning About Knowledge*, MIT Press, 1995; first paperback edition, 2003, whose pagination is cited here. Section 2.1, pp. 16 and 18 (nonempty letters and worlds); §3.1, pp. 51–52 (the language and unrestricted models), p. 53 (axioms A1–A2 and rules R1–R2), pp. 55–56 (Lemma 3.1.2), and pp. 56–58 (Theorem 3.1.3 and its canonical-model proof).
- A. Baltag and B. Renne, "Dynamic Epistemic Logic", *Stanford Encyclopedia of Philosophy*, [§2.1](https://plato.stanford.edu/entries/dynamic-epistemic/#PublAnnoLogi) (the basic modal language and PAL-friendly theories), [Appendix A, “Kripke model”](https://plato.stanford.edu/entries/dynamic-epistemic/appendix-A-kripke.html#Def-Kripke), and [Appendix D, “Normal modal logic”](https://plato.stanford.edu/entries/dynamic-epistemic/appendix-D-normal-ML.html).
