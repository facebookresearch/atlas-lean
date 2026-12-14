# Epistemic states embed in attention states

For every epistemic state $(K, w)$, that is, a finite multi-agent Kripke model with equivalence relations and a valuation of the atoms, together with a world, there is an [attention state](attention-models-and-attention-planning-tasks.md) $(M, w)$ such that, for every formula $\varphi$ of the language without attention atoms, $(K, w) \models \varphi$ if and only if $(M, w) \models \varphi$.

## Proof

Adding to $K$ any attention resource function $A$ (constant on each equivalence class of each agent's relation, for instance the constant function $0$) gives an attention model $M$ for which $(M, w)$ is as required, since the clauses for atoms and knowledge are those of $K$ for formulas without attention atoms.

## Depends on

- [Attention models and attention planning tasks](attention-models-and-attention-planning-tasks.md)
- [Epistemic logic models](../../../Logic/modal-logic/epistemic-logic-model-change-and-belief-revision/epistemic-logic/model.md)

## Proof depends on

None.

## Sources

- Gaia Belardinelli and Rasmus K. Rendsvig, "Epistemic Planning with Attention as a Bounded Resource", Logic, Rationality, and Interaction (LORI 2021), Lecture Notes in Computer Science 13039, pp. 14–30, Springer, 2021, <https://doi.org/10.1007/978-3-030-88708-7_2>. Read in arXiv:2105.09976v1, <https://arxiv.org/abs/2105.09976v1>; Section 3.1, Definition 12 and Proposition 14, and its one-line proof, numbering of arXiv:2105.09976v1.
