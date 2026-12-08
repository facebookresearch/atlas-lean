# CONSENSUS PATTERNS is NP-complete

The CONSENSUS PATTERNS decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONSENSUS PATTERNS belongs to NP](consensus-patterns-mem-np.md), and [SAT reduces to CONSENSUS PATTERNS](sat-dec-poly-many-one-red-consensus-patt.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CONSENSUS PATTERNS as a decision problem](consensus-patterns-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONSENSUS PATTERNS belongs to NP](consensus-patterns-mem-np.md)
- [SAT reduces to CONSENSUS PATTERNS](sat-dec-poly-many-one-red-consensus-patt.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. Li, B. Ma and L. Wang, "Finding similar regions in many sequences", Journal of Computer and System Sciences 65 (2002), 73-96, doi:10.1006/jcss.2002.1823 (Theorem 1: Consensus Patterns is NP-hard over an alphabet of size four).
