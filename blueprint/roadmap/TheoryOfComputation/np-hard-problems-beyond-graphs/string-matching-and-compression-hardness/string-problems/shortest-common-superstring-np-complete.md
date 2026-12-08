# SHORTEST COMMON SUPERSTRING is NP-complete

Instance: an alphabet $\{0, \dots, k - 1\}$, a finite list $R$ of strings over it, and a positive integer $K$. Question: is there a string $w$ over the alphabet with $|w| \le K$ that contains every $x \in R$ as a contiguous substring? This decision problem, with instances encoded as bitstrings and malformed or undecodable inputs as no-instances, is in NP, and every NP language reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SHORTEST COMMON SUPERSTRING belongs to NP](shortest-common-superstring-mem-np.md), and [SAT reduces to SHORTEST COMMON SUPERSTRING](sat-dec-poly-many-one-red-shortest-commo.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SHORTEST COMMON SUPERSTRING as a decision problem](shortest-common-superstring-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SHORTEST COMMON SUPERSTRING belongs to NP](shortest-common-superstring-mem-np.md)
- [SAT reduces to SHORTEST COMMON SUPERSTRING](sat-dec-poly-many-one-red-shortest-commo.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman, 1979, problem [SR9].

J. Gallant, D. Maier and J. A. Storer, "On finding minimal length superstrings", *Journal of Computer and System Sciences* 20 (1980), 50-58.
