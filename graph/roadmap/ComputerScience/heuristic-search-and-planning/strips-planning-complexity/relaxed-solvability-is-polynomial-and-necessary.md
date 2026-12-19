# Relaxed solvability is polynomial and necessary

For a STRIPS task in positive normal form with atom set $F$ and operator set $O$, and a state $s$:

1. there is a relaxed plan from $s$ if and only if the goal is contained in the relaxed reachable
   set from $s$;
2. the relaxed reachable set is reached after at most $\lvert F \rvert + 1$ rounds of the fixed-point
   iteration, each scanning all operators, so it is computed in time polynomial in $\lvert F \rvert$ and
   $\lvert O \rvert$ (for example $O((\lvert F \rvert + 1) \cdot \lvert O \rvert \cdot \lvert F \rvert)$ with set
   operations of cost $O(\lvert F \rvert)$);
3. for every sequence of operators $\pi$ that [executes](../propositional-strips-semantics/executes.md)
   from $s$ to a [goal state](../propositional-strips-semantics/is-goal-state.md) of the original task,
   each operator applicable in turn, $\pi^+$ is a relaxed plan from $s$, so relaxed unsolvability
   certifies unsolvability.

## Depends on

- [Positive normal form of a STRIPS task](positive-normal-form-of-a-strips-task.md)
- [Delete relaxation](delete-relaxation-of-strips-tasks.md)
- [Relaxed reachable set](relaxed-reachable-set.md)
- [Strict execution of a STRIPS plan](../propositional-strips-semantics/executes.md)
- [Goal state of a STRIPS task](../propositional-strips-semantics/is-goal-state.md)

## Related topics

- [Valid plan](../propositional-strips-semantics/valid-plan.md): its total result semantics, in which an inapplicable operator leaves the state unchanged, is not the strict execution that item 3 uses.

## Sources

- Foundations of AI: Automated Planning: Delete Relaxation Heuristics (slides) — University of Basel AI course (Helmert group): relaxed planning graphs and relaxed reachability. <https://ai.dmi.unibas.ch/_files/teaching/fs26/ai/slides/ai-f04-handout4.pdf>
- M. Helmert and G. Röger, *Planning and Optimization*, University of Basel, lecture slides of autumn 2025, Chapter D2, "Delete Relaxation: Properties of Relaxed Planning Tasks" (October 20, 2025): Lemma (Relaxation), parts 2 and 3 with $s' = s$, and Corollary (Relaxation Preserves Plans and Leads to Dominance), for operator sequences applicable in a state of a task in positive normal form ("If additionally $\pi$ leads to a goal state from state $s$, then $\pi^+$ leads to a goal state from state $s'$"; "If $\pi$ is a plan for $\Pi$, then $\pi^+$ is a plan for $\Pi^+$"). <https://ai.dmi.unibas.ch/_files/teaching/hs25/po/slides/po-d02-handout.pdf>
- T. Bylander, *The computational complexity of propositional STRIPS planning*, Artificial Intelligence 69 (1994) 165–204: PLANSAT is polynomial when operators have only positive preconditions and positive postconditions (Section 2 summary, proved in Section 3). <https://ai.dmi.unibas.ch/_files/teaching/hs20/po/misc/bylander-aij1994.pdf>
