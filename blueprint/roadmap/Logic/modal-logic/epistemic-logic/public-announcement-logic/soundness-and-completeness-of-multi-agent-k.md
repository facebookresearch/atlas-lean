# Soundness and completeness of multi-agent K

Fix a finite nonempty set of agents of size $n$ and a nonempty set of propositional letters. Take the fragment of [epistemic formulas](../formula.md) with classical Boolean connectives and one modality $K_a$ for each agent $a$, but without announcements or common knowledge. The Hilbert system $K_n$ consists of all substitution instances of classical propositional tautologies and the distribution schema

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

- R. Fagin, J. Y. Halpern, Y. Moses and M. Y. Vardi, *Reasoning About Knowledge*, MIT Press, 1995, §3.1: the language and unrestricted models (pp. 51–52), axioms A1–A2 and rules R1–R2 (p. 53), Lemma 3.1.2 (pp. 55–56), and Theorem 3.1.3 and its canonical-model proof (pp. 56–58).
- A. Baltag and B. Renne, "Dynamic Epistemic Logic", *Stanford Encyclopedia of Philosophy*, §2.1, basic modal language and PAL-friendly theories, <https://plato.stanford.edu/entries/dynamic-epistemic/#PublAnnoLogi>, and Appendix D, "Normal modal logic", <https://plato.stanford.edu/entries/dynamic-epistemic/appendix-D-normal-ML.html>.
