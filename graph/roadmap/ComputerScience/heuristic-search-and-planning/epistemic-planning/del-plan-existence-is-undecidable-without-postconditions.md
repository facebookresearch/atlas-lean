# Plan existence for S5 epistemic actions without postconditions is undecidable for two or more agents

In epistemic planning with at least two agents and equivalence (S5) accessibility relations, plan existence is undecidable already for purely epistemic actions, that is, event models without postconditions: for every fixed finite set of $n \ge 2$ agents, no algorithm decides, given an S5 epistemic state $(M, w)$ (a finite Kripke model with an equivalence relation for each agent and a designated world $w$), a finite set of S5 epistemic actions $(E, e)$ without postconditions (a finite nonempty set $E$ of events with an equivalence relation for each agent, a precondition $\mathrm{pre}(f)$ for each event $f$, and an actual event $e$) and a goal formula $\varphi_g$, whether some finite sequence of these actions is applicable and, by [product update](../../../Logic/modal-logic/epistemic-logic-model-change-and-belief-revision/finite-action-models/product-update.md), leads to a state satisfying the goal. The preconditions and the goal are formulas of the language $\varphi ::= p \mid \neg\varphi \mid \varphi \wedge \varphi \mid \Box_i \varphi$ over a countable set of atoms with at least two elements, which has no common knowledge operator.

## Depends on

- [Epistemic logic models](../../../Logic/modal-logic/epistemic-logic-model-change-and-belief-revision/epistemic-logic/model.md)
- [Action models](../../../Logic/modal-logic/epistemic-logic-model-change-and-belief-revision/finite-action-models/action-model.md)
- [Product update](../../../Logic/modal-logic/epistemic-logic-model-change-and-belief-revision/finite-action-models/product-update.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- Guillaume Aucher and Thomas Bolander, "Undecidability in Epistemic Planning", Proceedings of the 23rd International Joint Conference on Artificial Intelligence (IJCAI 2013), pp. 27–33, <https://www.ijcai.org/Proceedings/13/Papers/015.pdf>: the abstract, Section 2.1 (the language $\mathcal{L}(P, A)$ and epistemic states), Definitions 3 to 5 (epistemic actions, which have no postconditions, applicability and product update), Definition 6 (planning tasks: a single-pointed initial state, a finite set of actions and a goal formula of $\mathcal{L}(P, A)$), Definition 7 (the plan existence problem PlanEx(L, n), with $n$ the number of agents), Section 5.1 (the single-agent reductions) and Section 6, Theorem 4 (decidability for one agent) and Theorem 5 (undecidability in the two-agent S5 setting, for any $n \ge 2$).
- Gaia Belardinelli and Rasmus K. Rendsvig, "Epistemic Planning with Attention as a Bounded Resource", Logic, Rationality, and Interaction (LORI 2021), Lecture Notes in Computer Science 13039, pp. 14–30, Springer, 2021, <https://doi.org/10.1007/978-3-030-88708-7_2>. Read in arXiv:2105.09976v1, <https://arxiv.org/abs/2105.09976v1>; Section 4, the proof of Theorem 24, and Section 5.
