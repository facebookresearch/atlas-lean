# Generic best-first tree/graph search

Given a deterministic problem `P` with decidable
state equality and a `FinEnum` of the applicable actions at every state, `score` takes values in
a linearly ordered type and may use a node's state, legal plan from `P.initial`, and finite
nonnegative cost (zero at the root, increased by each step cost).

The frontier starts with only the root. In at most `fuel` removals, search picks a node of minimum
score, breaking ties by earliest insertion, and tests for a goal only on removal. Otherwise it
processes successors in enumeration order. In tree mode all children are enqueued without
recording reached states. Graph mode tracks the least generated cost for each reached state,
rejects equal or worse arrivals, and replaces an open node on a strict improvement. A strictly
better arrival at a closed state updates the recorded cost but is enqueued only if reopening is
enabled. Replacements and reinsertions go to the back of the insertion order.

`success plan cost` returns the selected goal's plan and cost. `failure` means the frontier is
empty, including when the last removal empties it. `exhausted` means there is no fuel and a
nonempty frontier (in particular at the root with zero fuel, even if it is a goal). This is a
bounded execution, not an optimality or unbounded termination guarantee.

## Sources

- Peter E. Hart, Nils J. Nilsson and Bertram Raphael, *A Formal Basis for the Heuristic Determination of Minimum Cost Paths*, §II-A, “Search Algorithm A*”, p. 102 (1968); abstracted score, insertion-order ties, configurable reopening by path cost, tree mode, and fuel as above.
