# PLANAR k-MEANS is NP-complete

PLANAR k-MEANS is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Mahajan, Nimbhorkar and Varadarajan (2012), Theorem 1, prove the NP-hardness of the planar $k$-means optimization problem. Membership of the decision problem in NP holds because an optimal clustering has the centroids of its clusters as centers, which are rational, so a partition of the points into at most $k$ clusters is a certificate.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PLANAR k-MEANS belongs to NP](planar-kmeans-mem-np.md), and [SAT reduces to PLANAR k-MEANS](sat-dec-poly-many-one-red-planar-kmeans.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PLANAR k-MEANS as a decision problem](planar-kmeans-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PLANAR k-MEANS belongs to NP](planar-kmeans-mem-np.md)
- [SAT reduces to PLANAR k-MEANS](sat-dec-poly-many-one-red-planar-kmeans.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
