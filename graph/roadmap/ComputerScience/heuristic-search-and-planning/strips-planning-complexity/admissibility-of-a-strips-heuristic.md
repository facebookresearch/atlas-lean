# Admissibility of a STRIPS heuristic

Consider a STRIPS task in positive normal form. It has a finite set $V$ of atoms, an initial state
$I \subseteq V$, a goal $G \subseteq V$ and a finite set $O$ of operators. Each $o \in O$ has a
precondition $\mathrm{pre}(o)$, add list $\mathrm{add}(o)$ and delete list $\mathrm{del}(o)$, all
subsets of $V$, and a cost $w(o) \in [0,\infty)$.

At a state $s \subseteq V$, operator $o$ is applicable if $\mathrm{pre}(o) \subseteq s$. Its successor
in the delete-first convention is $(s \setminus \mathrm{del}(o)) \cup \mathrm{add}(o)$.
For strict execution with add-then-delete progression, represent each operator in the task and
sequence with no negative preconditions and with delete list $D \setminus A$ in place of $D$, where
$A$ is its add list. This gives the same successor, since
$(s \cup A) \setminus (D \setminus A) = (s \setminus D) \cup A$.
A plan from $s$ is a finite sequence of operators, each applicable in turn, that ends in a state
containing $G$. Its cost is the sum of the operator costs, counting repetitions. The empty sequence
leaves $s$ unchanged and costs zero.

Write $h^*(s)$ for the minimum plan cost from $s$, or $\infty$ if there is no such plan.
A heuristic $h : 2^V \to [0,\infty]$ is **admissible** if $h(s) \le h^*(s)$ for every
$s \subseteq V$, not just those states reachable from $I$.

## Depends on

- [STRIPS task](../propositional-strips-semantics/task.md)
- [STRIPS operator](../propositional-strips-semantics/operator.md)
- [STRIPS state](../propositional-strips-semantics/state.md)
- [Applicable STRIPS operator](../propositional-strips-semantics/applicable.md)
- [Applying a STRIPS operator](../propositional-strips-semantics/apply.md)
- [Strict execution of a STRIPS plan](../propositional-strips-semantics/executes.md)
- [Goal state of a STRIPS task](../propositional-strips-semantics/is-goal-state.md)
- [Delete relaxation](delete-relaxation.md)

## Proof depends on

None.

## Sources

- M. Helmert and C. Domshlak, *Landmarks, Critical Paths and Abstractions: What's the Difference Anyway?*, ICAPS 2009, [authors' copy](https://ai.dmi.unibas.ch/papers/helmert-domshlak-icaps2009.pdf), PDF p. 2, Definition 1 and the paragraphs on operator application, plans and heuristics. The rewriting for add-then-delete progression is the set identity above, not taken from this source.
