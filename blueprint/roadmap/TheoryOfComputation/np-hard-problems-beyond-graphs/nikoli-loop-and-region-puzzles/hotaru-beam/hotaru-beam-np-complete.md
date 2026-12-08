# HOTARU BEAM is NP-complete

The decision problem HOTARU BEAM belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HOTARU BEAM belongs to NP](hotaru-beam-mem-np.md), and [SAT reduces to HOTARU BEAM](sat-dec-poly-many-one-red-hotaru-beam.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HOTARU BEAM as a decision problem](hotaru-beam-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HOTARU BEAM belongs to NP](hotaru-beam-mem-np.md)
- [SAT reduces to HOTARU BEAM](sat-dec-poly-many-one-red-hotaru-beam.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- T. Otsuji, P. Fulla and T. Fukunaga, "NP-completeness and physical zero-knowledge proof of Hotaru Beam", in *Computing and Combinatorics* (COCOON 2024), Lecture Notes in Computer Science, Springer (2025), 239-251, doi:10.1007/978-981-96-1090-7_20 (Section 2: the rules; Theorem 1); preprint arXiv:2603.01393.
