# HITTING SET with subsets of size at most 2 is NP-complete

The decision problem [HITTING SET with subsets of size at most 2](hitting-set-size-two-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HITTING SET with subsets of size at most 2 belongs to NP](hitting-set-size-two-mem-np.md), and [SAT reduces to HITTING SET with subsets of size at most 2](sat-dec-poly-many-one-red-hitting-set-si.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Hitting Set Size Two Dec](hitting-set-size-two-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HITTING SET with subsets of size at most 2 belongs to NP](hitting-set-size-two-mem-np.md)
- [SAT reduces to HITTING SET with subsets of size at most 2](sat-dec-poly-many-one-red-hitting-set-si.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SP8] HITTING SET, p. 222, comment: "Remains NP-complete even if |c| ≤ 2 for all c ∈ C".
- R. M. Karp, "Reducibility among combinatorial problems", in Complexity of Computer Computations (R. E. Miller and J. W. Thatcher, eds.), Plenum Press (1972), 85-103, doi:10.1007/978-1-4684-2001-2_9 (VERTEX COVER).
