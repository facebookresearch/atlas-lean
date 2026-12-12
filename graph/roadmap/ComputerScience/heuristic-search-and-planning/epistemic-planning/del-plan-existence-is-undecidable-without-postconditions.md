# Plan existence for S5 epistemic actions without postconditions is undecidable for two or more agents

In epistemic planning with at least two agents and equivalence (S5) accessibility relations, plan existence is undecidable already for purely epistemic actions, that is, event models without postconditions: for every fixed $n \ge 2$, no algorithm decides, given an S5 epistemic state, a set of $n$ S5 epistemic actions without postconditions and a goal formula, whether some finite sequence of these actions is applicable and, by [product update](epistemic-planning-problem.md), leads to a model satisfying the goal.

## Remarks

The source's claims beyond the statement above. On the setting: "Undecidability holds already in the S5 setting with at least 2 agents, and even with 1 agent in S4." (Aucher and Bolander, abstract.) On decidability: "PlanEx(K45, 1) and PlanEx(S5, 1) are decidable." (Theorem 4.) On later work with a bound on the modal depth of preconditions: "The plan existence problem for DEL epistemic actions with preconditions of modal depth at most n and without postconditions PlanEx-T (n, −1) is undecidable for n ≥ 2 [8]." (Belardinelli and Rendsvig, Section 4, proof of Theorem 24, where [8] is Bolander, Charrier, Pinchinat and Schwarzentruber.) On the number of agents: "Epistemic planning task classes have earlier been investigated by number of agents, with the single-agent case decidable [7], and the n-agent n ≥ 2 cases undecidable [2] (both without postconditions)." (Belardinelli and Rendsvig, Section 5, where [2] is Aucher and Bolander.)

## Sources

- Guillaume Aucher and Thomas Bolander, "Undecidability in Epistemic Planning", Proceedings of the 23rd International Joint Conference on Artificial Intelligence (IJCAI 2013), pp. 27–33, <https://www.ijcai.org/Proceedings/13/Papers/015.pdf>: the abstract, Definition 7 (the plan existence problem PlanEx(L, n), with $n$ the number of actions), Theorem 4 and Theorem 5 (undecidability in the two-agent S5 setting, for any $n \ge 2$).
- Gaia Belardinelli and Rasmus K. Rendsvig, "Epistemic Planning with Attention as a Bounded Resource", LORI 2021, Lecture Notes in Computer Science 13039, <https://doi.org/10.1007/978-3-030-88708-7_2>. Read in arXiv:2105.09976v1, <https://arxiv.org/abs/2105.09976v1>; Section 4, the proof of Theorem 24, and Section 5.
