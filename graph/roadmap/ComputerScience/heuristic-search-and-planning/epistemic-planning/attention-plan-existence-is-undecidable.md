# Plan existence with attention actions is undecidable, already for actions with trivial questions

Epistemic planning with attention as a bounded resource inherits the undecidability of epistemic planning in dynamic epistemic logic: for two or more agents, no algorithm decides whether an attention planning task has a solution, already when every action asks only the trivial question.

**Theorem (Belardinelli and Rendsvig).** For every fixed agent set $I$ with at least two agents, $\mathsf{PlanEx}$-$\mathcal{T}_{\mathsf{triv}}$ is undecidable: no algorithm decides, given an [attention planning task](attention-models-and-attention-planning-tasks.md) $T = (s_0, \Sigma, \varphi_g)$ with $\Sigma$ a finite set of attention actions with trivial questions, whether $T$ has a solution (Theorem 24 of the source, whose proof produces only such actions, by Proposition 18).

The agent set $I$ and the attention bound $N$ are fixed throughout the source; the task (initial attention state, actions and goal) is the input. The source's proof transfers the undecidability of DEL plan existence without postconditions, which holds for two or more agents and fails for one, where that problem is decidable (Section 5 of the source); so the theorem is stated for $|I| \ge 2$. The source states Theorem 24 for the class $\mathsf{all}$ of all attention actions, but its update (Definition 8) can leave the attention states, on which it is defined, so iterated updates by general attention actions are not settled by the source; the trivial-question actions of its proof keep every reached state an attention state. For the same reason the source's decidability result for no-free-lunch actions (Theorem 25), whose updates use the question filter, is not stated here.

## Depends on

- [Attention models and attention planning tasks](attention-models-and-attention-planning-tasks.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof

Map a plan existence task of DEL (an S5 epistemic state $(K, w)$, a finite set $\Sigma$ of S5 epistemic actions without postconditions and a goal formula $\varphi$) to the attention planning task whose initial state is the attention state $(M, w)$ given for $(K, w)$ by [the embedding of epistemic states](epistemic-states-embed-in-attention-states.md), whose actions are the trivial-question attention actions $Y_X$ given for $X \in \Sigma$ by [the embedding of epistemic actions](epistemic-actions-without-postconditions-embed-in-attention-actions.md), and whose goal is $\varphi$. This map is computable. The update by a trivial-question attention action has as epistemic part the product update of the underlying model, so, by induction on the length of a plan, a finite sequence of actions is applicable and reaches a model satisfying $\varphi$ in one task if and only if it does in the other; preconditions and goal contain no attention atoms. Hence a decider for $\mathsf{PlanEx}$-$\mathcal{T}_{\mathsf{triv}}$ with $|I|$ agents would decide the DEL plan existence problem, which is undecidable.

## Proof depends on

- [Plan existence for S5 epistemic actions without postconditions is undecidable for two or more agents](del-plan-existence-is-undecidable-without-postconditions.md)
- [Epistemic states embed in attention states](epistemic-states-embed-in-attention-states.md)
- [Epistemic actions without postconditions embed in attention actions](epistemic-actions-without-postconditions-embed-in-attention-actions.md)

## Sources

- Gaia Belardinelli and Rasmus K. Rendsvig, "Epistemic Planning with Attention as a Bounded Resource", Logic, Rationality, and Interaction (LORI 2021), Lecture Notes in Computer Science 13039, pp. 14–30, Springer, 2021, <https://doi.org/10.1007/978-3-030-88708-7_2>. Read in arXiv:2105.09976v1, <https://arxiv.org/abs/2105.09976v1>; Theorem 24 (undecidability) and its proof, Theorem 25 (decidability for nfl), Definitions 9, 22 and 23, Propositions 14 and 18, numbering of arXiv:2105.09976v1.
