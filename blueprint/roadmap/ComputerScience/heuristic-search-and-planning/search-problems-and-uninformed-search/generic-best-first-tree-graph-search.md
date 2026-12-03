# Generic best-first tree/graph search

Let $P$ be a deterministic search problem with decidable equality of states and the applicable actions at every state listed in a fixed finite order, and let a *score* with values in a linearly ordered set be given for each search node as a function of its state, its legal plan from the initial state and its finite nonnegative path cost (zero at the root, increased by each step cost). Generic best-first search, in *tree mode* or in *graph mode* (with or without reopening) and with *fuel* $N$, starts with a frontier holding only the root and performs at most $N$ removals. Each removes a node of minimal score, ties broken by earliest insertion, and returns its plan and cost if its state is a goal (the goal test on removal); otherwise it processes the children, in the order of the actions.
- In tree mode every child is inserted, and no record of reached states is kept.
- In graph mode the search inserts children at unreached states, and the least cost generated for each reached state is recorded. An arrival at a reached state with equal or greater cost is rejected; a strictly cheaper arrival replaces an open node, and at a closed state it updates the recorded cost and is inserted again only if reopening is enabled. Replacements and reinsertions go to the back of the insertion order.

The outcome is *success*, with the plan and cost of the selected goal; *failure*, when the frontier is empty, including when the last removal empties it; or *exhaustion*, when the fuel is spent and the frontier is nonempty (in particular with fuel $0$ at the root, even if it is a goal).

## Remarks

Hart, Nilsson and Raphael's algorithm A\* (Section II-A, p. 102) is a best-first graph search that selects an open node of least $\hat f$, resolves ties by a fixed rule, tests for a goal when a node is selected and reopens closed nodes whose estimate decreases; the score abstracts the evaluation function. The fuel is an editorial convention for executions on infinite state spaces: this is a bounded execution, and termination and optimality are separate theorems under explicit finiteness and cost hypotheses.

## Sources

- P. E. Hart, N. J. Nilsson and B. Raphael, *A formal basis for the heuristic determination of minimum cost paths*, IEEE Transactions on Systems Science and Cybernetics 4(2) (1968) 100–107: the search algorithm A\* of Section II-A (p. 102), a best-first graph search that selects an open node of least $\hat f$, resolves ties by a fixed rule, tests for a goal when a node is selected and reopens closed nodes whose estimate decreases. The scheme above abstracts the evaluation function; the fuel semantics is an editorial convention for executions on infinite state spaces. <https://ai.stanford.edu/~nilsson/OnlinePubs-Nils/PublishedPapers/astar.pdf>
