# Epistemic actions without postconditions embed in attention actions

For every epistemic action $X$ without postconditions, that is, an event model $(E, Q, \mathrm{pre}, \mathrm{post})$ with $\mathrm{post}(e)(p) = p$ for all events $e$ and atoms $p$ and an actual event, there is an equivalent [attention action](attention-models-and-attention-planning-tasks.md) $Y$: for every attention state $(M, w)$ and every formula $\varphi$ of the language, $(M, w)Y \models \varphi$ if and only if $K(M, w)X \models \varphi$, where $K(M, w)$ is the epistemic state underlying $(M, w)$ and $(M, w)Y$, respectively $K(M, w)X$, is the update by $Y$, respectively the [product update](epistemic-planning-problem.md) by $X$.

The attention action $Y$ has the same events, relations and preconditions as $X$, every agent's question is $\top$ and the relation $Q^\ast_i$ is the identity on the events, so that no agent spends attention and no question filters the update.

## Sources

- Gaia Belardinelli and Rasmus K. Rendsvig, "Epistemic Planning with Attention as a Bounded Resource", Logic, Rationality, and Interaction (LORI 2021), Lecture Notes in Computer Science 13039, pp. 14–30, Springer, 2021, <https://doi.org/10.1007/978-3-030-88708-7_2>. Read in arXiv:2105.09976v1, <https://arxiv.org/abs/2105.09976v1>; Section 3.2, Definitions 15 to 17 and Proposition 18 and its proof sketch, and the full proof of Proposition 18 in the proof appendix (the costs $c_i(\varphi, f) = 0$ and the questions $\top$), numbering of arXiv:2105.09976v1.
