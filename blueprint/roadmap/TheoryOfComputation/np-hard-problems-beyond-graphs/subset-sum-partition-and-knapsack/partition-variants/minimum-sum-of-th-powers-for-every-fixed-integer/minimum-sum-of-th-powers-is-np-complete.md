# MINIMUM SUM OF `α`-TH POWERS is NP-complete for every fixed integer `α ≥ 2`

For every `α : ℕ` with `2 ≤ α`, the decision problem [MINIMUM SUM OF `α`-TH POWERS](minimum-sum-of-alpha-powers-dec.md) at `α` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM SUM OF `α`-TH POWERS belongs to NP for every fixed integer `α ≥ 2`](minimum-sum-of-alpha-powers-mem-np.md), and [SAT reduces to MINIMUM SUM OF `α`-TH POWERS for every fixed integer `α ≥ 2`](sat-dec-poly-many-one-red-minimum-sum-of.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Minimum Sum Of Alpha Powers Dec](minimum-sum-of-alpha-powers-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM SUM OF `α`-TH POWERS belongs to NP for every fixed integer `α ≥ 2`](minimum-sum-of-alpha-powers-mem-np.md)
- [SAT reduces to MINIMUM SUM OF `α`-TH POWERS for every fixed integer `α ≥ 2`](sat-dec-poly-many-one-red-minimum-sum-of.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SP19] MINIMUM SUM OF SQUARES, p. 225, comment: NP-completeness is preserved if the exponent `2` is replaced by any fixed rational `α > 1` (stated here for the integer exponents `α ≥ 2`).
