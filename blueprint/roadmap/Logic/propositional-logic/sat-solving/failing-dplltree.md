# Failing DPLLTree

A finite failing DPLL tree carrying assignment histories. Starting at `[]`, freshness
ensures that each history represents a partial assignment to the variables of `F`.
Decision nodes have both Boolean extensions; unit nodes have the satisfying extension of a
residual unit clause; leaves falsify an original clause. A unit clause has one distinct literal,
allowing repeated copies of that literal in the list representation.

## Sources

- J. Nordström, *On the interplay between proof complexity and SAT solving*, ACM SIGLOG News 2(3):19–44 (2015), Section 3.
