# Two-agent box words under b-commutativity

Let $A=\{0,1\}$, let $i,j\in A$ be distinct, and fix an integer $b>1$. Let $\varphi$ be any formula built from a finite set of atoms by Boolean connectives, the two knowledge operators and common knowledge for nonempty groups of agents. For every finite word $v_1\cdots v_s$ over $A$, the following is a theorem of $\mathrm C^b\text{-}\mathrm{S5}_2$:

$$
(\Box_i\Box_j)^b\varphi\;\longrightarrow\;\Box_{v_1}\cdots\Box_{v_s}\varphi.
$$

Here $\Box_i$ is knowledge for agent $i$, the exponent repeats the pair of boxes $b$ times, and the right side for the empty word is $\varphi$. The logic is two-agent S5 with the axiom that the $b$ repeated pairs of boxes can be exchanged for $b$ pairs in the opposite order.

## Depends on

- [Epistemic formulas](../../../../Logic/modal-logic/epistemic-logic/formula.md)
- [The b-commutativity axiom](../epistemic-planning-under-b-commutativity.md)

## Proof depends on

- [Truth axiom T](../../../../Logic/modal-logic/epistemic-logic/valid-know-truth.md)
- [Positive introspection axiom 4](../../../../Logic/modal-logic/epistemic-logic/valid-know-pos.md)

## Sources

- A. Burigana, P. Felli, M. Montali and N. Troquard, [“A Semantic Approach to Decidability in Epistemic Planning,” ECAI 2023](https://cris.unibo.it/bitstream/11585/963908/2/FAIA-372-FAIA230286.pdf), §4.1, p. 324, proof sketch of Theorem 4; [extended version, Appendix B.1.1, Lemma B.1](https://arxiv.org/pdf/2307.15485v1#page=10).
