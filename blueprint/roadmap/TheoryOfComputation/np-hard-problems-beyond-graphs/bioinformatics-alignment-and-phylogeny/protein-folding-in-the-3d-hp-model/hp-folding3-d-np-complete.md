# PROTEIN FOLDING IN THE 3D HP MODEL is NP-complete

The decision problem [PROTEIN FOLDING IN THE HP
MODEL](../protein-folding-in-the-2d-hp-model/hp-folding-dec.md) in dimension $3$ belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PROTEIN FOLDING IN THE 3D HP MODEL belongs to NP](hp-folding3-d-mem-np.md), and [SAT reduces to PROTEIN FOLDING IN THE 3D HP MODEL](sat-dec-poly-many-one-red-hp-folding3-d.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PROTEIN FOLDING IN THE HP MODEL as a decision problem](../protein-folding-in-the-2d-hp-model/hp-folding-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PROTEIN FOLDING IN THE 3D HP MODEL belongs to NP](hp-folding3-d-mem-np.md)
- [SAT reduces to PROTEIN FOLDING IN THE 3D HP MODEL](sat-dec-poly-many-one-red-hp-folding3-d.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- B. Berger and T. Leighton, "Protein folding in the hydrophobic-hydrophilic (HP) model is NP-complete", Journal of Computational Biology 5 (1998), 27-40, doi:10.1089/cmb.1998.5.27.
