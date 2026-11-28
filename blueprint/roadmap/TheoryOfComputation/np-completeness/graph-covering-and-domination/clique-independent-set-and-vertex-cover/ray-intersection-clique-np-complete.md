# CLIQUE in ray intersection graphs is NP-complete

CLIQUE in ray intersection graphs is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Garey and Johnson (1979), [GT19]; NP-hardness, with the rays given by integer coordinates: Cabello, Cardinal and Langerman (2013), Lemma 2.8 and Theorem 2.10; membership: a clique is a polynomial-time checkable certificate.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CLIQUE in ray intersection graphs belongs to NP](ray-intersection-clique-mem-np.md), and [SAT reduces to CLIQUE in ray intersection graphs](sat-dec-poly-many-one-red-ray-intersecti.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CLIQUE in ray intersection graphs as a decision problem](ray-intersection-clique-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CLIQUE in ray intersection graphs belongs to NP](ray-intersection-clique-mem-np.md)
- [SAT reduces to CLIQUE in ray intersection graphs](sat-dec-poly-many-one-red-ray-intersecti.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
