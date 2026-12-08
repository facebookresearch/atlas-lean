# COMMUNICATION COMPLEXITY is NP-complete

The COMMUNICATION COMPLEXITY decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COMMUNICATION COMPLEXITY belongs to NP](communication-complexity-mem-np.md), and [SAT reduces to COMMUNICATION COMPLEXITY](sat-dec-poly-many-one-red-communication.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [COMMUNICATION COMPLEXITY as a decision problem](communication-complexity-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COMMUNICATION COMPLEXITY belongs to NP](communication-complexity-mem-np.md)
- [SAT reduces to COMMUNICATION COMPLEXITY](sat-dec-poly-many-one-red-communication.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. Hirahara, R. Ilango and B. Loff, "Communication complexity is NP-hard", arXiv:2507.10426 (2025).
- S. Gaspers, T. Z. He and S. Mackenzie, "NP-hardness and additive inapproximability of deterministic communication complexity", arXiv:2508.05597 (2025).
- A. C.-C. Yao, "Some complexity questions related to distributive computing", Proceedings of the 11th Annual ACM Symposium on Theory of Computing (1979), 209-213, doi:10.1145/800135.804414.
- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 5 (1984), 595-609, doi:10.1016/0196-6774(84)90010-5, entry [1] COMMUNICATION COMPLEXITY.
