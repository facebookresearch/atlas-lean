# MAP LABELING WITH FOUR POSITIONS is NP-complete

The decision problem MAP LABELING WITH FOUR POSITIONS is NP-complete: it belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

The labels here may touch: two labels conflict only when their interiors overlap. Formann and
Wagner distinguish open and closed labels.

Source: Formann and Wagner (1991).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAP LABELING WITH FOUR POSITIONS belongs to NP](map-labeling-four-position-mem-np.md), and [SAT reduces to MAP LABELING WITH FOUR POSITIONS](sat-dec-poly-many-one-red-map-labeling-f.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MAP LABELING WITH FOUR POSITIONS](map-labeling-four-position-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAP LABELING WITH FOUR POSITIONS belongs to NP](map-labeling-four-position-mem-np.md)
- [SAT reduces to MAP LABELING WITH FOUR POSITIONS](sat-dec-poly-many-one-red-map-labeling-f.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
