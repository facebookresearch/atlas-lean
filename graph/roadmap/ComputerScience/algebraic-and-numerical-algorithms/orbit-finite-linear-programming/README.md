# Orbit-finite linear programming

Systems of linear inequalities whose rows and unknowns are indexed by orbit-finite sets with atoms, and the decidability of their real and integer solvability.

- [Orbit-finite systems of linear inequalities](orbit-finite-systems-of-linear-inequalities.md)
- [Counter machines with simultaneous updates and zero tests](simultaneous-counter-instructions.md)
- [One-hot control in simultaneous counter instructions](one-hot-control-in-simultaneous-counter-instructions.md)
- [Undecidability of reachability for simultaneous zero-test instructions](undecidability-of-reachability-for-simultaneous-zero-test-instructions.md)
- [The degree constraints on atoms give a path and disjoint cycles](degree-constraints-on-atoms.md)
- [Undecidability of finitary integer solvability over equality atoms](finitary-integer-solvability.md)

## Related problems

For real solutions with only finitely many nonzero entries, Ghosh, Hofman and Lasota give an exponential-time decision procedure that runs in polynomial time at fixed atom dimension (Theorem 18). The dimension bounds the number of atoms in the least support of any row or column index.

For integers, Theorem 19 states that finitary solvability of the inequalities is undecidable. In the proposed reduction in §9, constraint (49) on non-edges obstructs the construction of a solution from a run in Lemma 68. This gap does not refute Theorem 19. The reduction still needs corrected constraints and a proof in both directions.

If Theorem 19 holds, the reductions of Theorem 17 also give undecidability for inequalities with finitely supported integer solutions and for equations with finitely supported nonnegative integer solutions. Finite support means invariance under permutations fixing a finite set of atoms pointwise. Requiring only finitely many nonzero entries instead gives the distinct, decidable problem of finitary nonnegative integer solvability for equations (Theorem 20).

The authors describe a reduction of atom dimension $3$ and ask whether dimension $2$ suffices.

## Sources

- A. Ghosh, P. Hofman and S. Lasota, [*Orbit-finite linear programming*](https://arxiv.org/abs/2302.00802v4), §§1–2 and §3, Definition 11 (dimension, support and finitary vectors), §4, Theorems 17–20 and the input representation on p. 12 (solvability variants and complexity), §9, (49) and Lemma 68 (the proposed reduction), and §10, Question 6 (dimension of the reduction).
