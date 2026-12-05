# Recursive-call bound for deterministic DPLL

On a CNF formula with $n$ distinct occurring variables, the [deterministic DPLL search](dpll.md) evaluates at most $2^{n+1}-1$ calls to its recursive procedure, counting the root and each visited child once.

**Input and cost.** Use the ASCII DIMACS CNF encoding: after a `p cnf` header giving a variable bound and clause count, each literal is a nonzero signed decimal integer and `0` ends a clause. Decode the lists in order, keeping repetitions, with $i$ read as the literal $(i, \mathrm{true})$ and $-i$ as $(i, \mathrm{false})$. The parameter $n$ counts distinct absolute literal identifiers in the clause data, not the variable bound in the header. The cost here counts search calls after decoding; it does not count bytes read, bit operations, clause scans, or time spent computing restrictions.

**Bound.** The search has [depth at most $n$](search-depth.md). A unit step has one child; a split has at most two, since a successful first branch can short-circuit the second. Level $i$ therefore has at most $2^i$ visited calls. Summing from $i=0$ to $n$ gives the bound. When $n=0$ the single root already accounts for the entire search, whether the formula has no clauses or contains an empty clause. This is an upper bound, not a claim that some input attains it.

## Depends on

- [The DPLL procedure](dpll.md)
- [DPLL with a fuel budget](decide-with-fuel.md)
- [Variables of a CNF formula](../../conjunctive-normal-form/vars-2.md)

## Proof depends on

- [Fuel suffices for deterministic DPLL search](search-depth.md)

## Sources

- University of Freiburg, [*SAT*, Lecture 3](https://cca.informatik.uni-freiburg.de/sat/ss23/03/), DPLL worst-case search as a binary tree of depth equal to the number of variables. The bound above counts tree nodes rather than machine steps.
- [*Satisfiability: Suggested Format*](https://www.cs.ubc.ca/~babic/doc/dimacs_cnf.pdf), revision of May 8, 1993, §2.1, “Problem line” and “The Clauses,” for the input encoding.
- [`decideWithFuel`](https://github.com/facebookresearch/atlas-lean/blob/3886b6855080b5e7cd6e20919fa0cb32de8f501e/CSLibExt/Algorithms/SAT/DPLL/Solver.lean#L89-L104), the unit and split recursion clauses.
