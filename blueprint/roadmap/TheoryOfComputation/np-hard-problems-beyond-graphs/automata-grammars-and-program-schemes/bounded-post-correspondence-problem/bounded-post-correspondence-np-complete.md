# BOUNDED POST CORRESPONDENCE is NP-complete

The BOUNDED POST CORRESPONDENCE decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BOUNDED POST CORRESPONDENCE PROBLEM belongs to NP](bounded-post-correspondence-mem-np.md), and [SAT reduces to BOUNDED POST CORRESPONDENCE PROBLEM](sat-dec-poly-many-one-red-bounded-post-c.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [BOUNDED POST CORRESPONDENCE as a decision problem](bounded-post-correspondence-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BOUNDED POST CORRESPONDENCE PROBLEM belongs to NP](bounded-post-correspondence-mem-np.md)
- [SAT reduces to BOUNDED POST CORRESPONDENCE PROBLEM](sat-dec-poly-many-one-red-bounded-post-c.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR11] BOUNDED POST CORRESPONDENCE PROBLEM (reference: [Constable, Hunt, and Sahni, 1974]; generic transformation).
- R. L. Constable, H. B. Hunt III and S. Sahni, "On the computational complexity of scheme equivalence", Technical Report 74-201, Department of Computer Science, Cornell University (1974), hdl:1813/6041, proof of Proposition 2.21.
