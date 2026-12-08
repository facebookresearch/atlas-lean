# Boolean gap-2CSP is decidable in polynomial time

Every promise problem on binary constraint graphs over the alphabet $\{0,1\}$ whose yes-instances are satisfiable and whose no-instances are unsatisfiable lies in $\mathrm{PromiseP}$; there is a single deterministic polynomial-time algorithm for all of them. In particular the gap problem $\mathrm{gapCSP}^{\{0,1\}}_\tau$ (satisfiable versus at least a $\tau(n)$ fraction violated) is in $\mathrm{PromiseP}$ for every positive threshold function $\tau$. If every language in NP has a nonadaptive polynomial-time Boolean PCP verifier using logarithmic randomness and at most two proof queries, with perfect completeness and a constant positive soundness gap, then P = NP.

## Proof sketch

Each binary constraint on Boolean labels is a set of allowed pairs, expressible as a conjunction of clauses of width at most two on the two label bits. The graph is satisfiable iff the resulting 2-CNF is, and 2-SAT is decidable in polynomial time by the implication-graph algorithm.

## Sources

- O. Goldreich, "Computational Complexity: A Conceptual Perspective", Cambridge University Press, 2008.
