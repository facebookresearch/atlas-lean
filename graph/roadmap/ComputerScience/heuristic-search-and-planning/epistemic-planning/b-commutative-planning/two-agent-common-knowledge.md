# Common knowledge as alternating boxes for two agents

Let $A=\{0,1\}$ and let $i,j\in A$ be distinct. Let $\varphi$ be any formula built from a finite set of atoms by Boolean connectives, the two knowledge operators and common knowledge for nonempty groups of agents. For every integer $b>1$, the following equivalence is a theorem of $\mathrm C^b\text{-}\mathrm{S5}_2$:

$$
(\Box_i\Box_j)^b\varphi\;\longleftrightarrow\; C_A\varphi.
$$

The left side consists of $b$ repetitions of the two knowledge operators. The right side is common knowledge for the whole group: $\varphi$ holds at every world reachable along a finite path of either agent's accessibility steps, including the zero-step path. The equivalence is for two agents and requires their $b$-commutativity axiom.

## Depends on

- [The b-commutativity axiom](../epistemic-planning-under-b-commutativity.md)
- [Epistemic formulas](../../../../Logic/modal-logic/epistemic-logic/formula.md)
- [Satisfaction of knowledge and common knowledge](../../../../Logic/modal-logic/epistemic-logic/sat.md)

## Proof depends on

- [Two-agent box words under b-commutativity](two-agent-box-words.md)

## Sources

- A. Burigana, P. Felli, M. Montali and N. Troquard, [“A Semantic Approach to Decidability in Epistemic Planning,” ECAI 2023](https://cris.unibo.it/bitstream/11585/963908/2/FAIA-372-FAIA230286.pdf), §4.1, p. 324, proof sketch of Theorem 4; [extended version, Appendix B.1.1, Theorem B.1](https://arxiv.org/pdf/2307.15485v1#page=10).
