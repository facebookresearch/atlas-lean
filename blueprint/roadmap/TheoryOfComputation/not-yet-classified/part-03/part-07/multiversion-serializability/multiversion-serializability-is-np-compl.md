# MULTIVERSION SERIALIZABILITY is NP-complete

The decision problem [MULTIVERSION SERIALIZABILITY](multiversion-serializability-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIVERSION SERIALIZABILITY belongs to NP](multiversion-serializability-mem-np.md), and [SAT reduces to MULTIVERSION SERIALIZABILITY](sat-dec-poly-many-one-red-multiversion-s.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Multiversion Serializability Dec](multiversion-serializability-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTIVERSION SERIALIZABILITY belongs to NP](multiversion-serializability-mem-np.md)
- [SAT reduces to MULTIVERSION SERIALIZABILITY](sat-dec-poly-many-one-red-multiversion-s.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-completeness/satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 4 (1983), 286-300, doi:10.1016/0196-6774(83)90028-7, problem [5] MULTIVERSION SERIALIZABILITY (the problem, credited to Papadimitriou and Kanellakis, transformation from POLYGRAPH ACYCLICITY).
- C. H. Papadimitriou and P. C. Kanellakis, "On concurrency control by multiple versions", Proc. 1st ACM SIGACT-SIGMOD Symp. on Principles of Database Systems (1982), 76-82, doi:10.1145/588111.588125, and ACM Trans. Database Systems 9 (1984), 89-99, doi:10.1145/348.318588.
- C. H. Papadimitriou, "The serializability of concurrent database updates", J. ACM 26 (1979), 631-653, doi:10.1145/322154.322158 (the semantics of schedules: written values are uninterpreted functions of the values the transaction read at earlier steps, and two schedules are equivalent when they leave the same final values under every interpretation).
