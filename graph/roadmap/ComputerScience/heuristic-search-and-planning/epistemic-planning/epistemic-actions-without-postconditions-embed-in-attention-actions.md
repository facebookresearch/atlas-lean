# Epistemic actions without postconditions embed in attention actions

Let $X = (E, (Q_i)_{i \in I}, \mathrm{pre}, e)$ be an epistemic action without postconditions: a finite nonempty set $E$ of events, an equivalence relation $Q_i$ on $E$ for each agent $i$, a precondition $\mathrm{pre}(e') \in \mathcal{L}$ for each event $e'$, where $\mathcal{L}$ is the language of [attention states](attention-models-and-attention-planning-tasks.md), and an actual event $e$, with $\mathrm{post}(e')(p) = p$ for all events $e'$ and atoms $p$. Then there is an [attention action](attention-models-and-attention-planning-tasks.md) $Y$ such that for every attention state $(M, w)$: $Y$ is applicable to $(M, w)$ if and only if $X$ is applicable to $\mathrm{Epi}(M, w)$, and in that case, for every formula $\varphi \in \mathcal{L}$, $(M, w) \otimes Y \models \varphi$ if and only if $\mathrm{Epi}(M, w) \otimes X \models \varphi$. Here $\mathrm{Epi}(M, w)$ is the epistemic state underlying $(M, w)$, the Kripke rendition of $(M, w)$ in the source (Definition 12), the Kripke model $(W, R, V')$ of $M$ in which $V'$ differs from $V$ on the attention atoms so that $(\alpha_i = n)$ holds exactly at the worlds $w'$ with $A_i(w') = n$ and $(\alpha_i < n)$ exactly at those with $A_i(w') < n$, as in the embedding of attention states of the source (Proposition 13); and $\otimes$ is the update by $Y$, respectively the [product update](../../../Logic/modal-logic/epistemic-logic-model-change-and-belief-revision/finite-action-models/product-update.md) by $X$.

The attention action $Y$ has the same events, relations and preconditions as $X$, every agent's question is $\top$ and the relation $Q^\ast_i$ is the identity on the events and the cost function is constantly $0$, so that no agent spends attention and no question filters the update.

## Depends on

- [Attention models and attention planning tasks](attention-models-and-attention-planning-tasks.md)
- [Epistemic logic models](../../../Logic/modal-logic/epistemic-logic-model-change-and-belief-revision/epistemic-logic/model.md)
- [Action models](../../../Logic/modal-logic/epistemic-logic-model-change-and-belief-revision/finite-action-models/action-model.md)
- [Product update](../../../Logic/modal-logic/epistemic-logic-model-change-and-belief-revision/finite-action-models/product-update.md)

## Proof depends on

None.

## Sources

- Gaia Belardinelli and Rasmus K. Rendsvig, "Epistemic Planning with Attention as a Bounded Resource", Logic, Rationality, and Interaction (LORI 2021), Lecture Notes in Computer Science 13039, pp. 14–30, Springer, 2021, <https://doi.org/10.1007/978-3-030-88708-7_2>. Read in arXiv:2105.09976v1, <https://arxiv.org/abs/2105.09976v1>; Section 3.2, Definitions 15 to 17 and Proposition 18 and its proof sketch, and the full proof of Proposition 18 in the proof appendix (the costs $c_i(\varphi, f) = 0$ and the questions $\top$), numbering of arXiv:2105.09976v1.
