# RECTILINEAR STEINER ARBORESCENCE is NP-complete

RECTILINEAR STEINER ARBORESCENCE is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Shi and Su (2006).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RECTILINEAR STEINER ARBORESCENCE belongs to NP](rectilinear-steiner-arborescence-mem-np.md), and [SAT reduces to RECTILINEAR STEINER ARBORESCENCE](sat-dec-poly-many-one-red-rectilinear-st.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [RECTILINEAR STEINER ARBORESCENCE as a decision problem](rectilinear-steiner-arborescence-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RECTILINEAR STEINER ARBORESCENCE belongs to NP](rectilinear-steiner-arborescence-mem-np.md)
- [SAT reduces to RECTILINEAR STEINER ARBORESCENCE](sat-dec-poly-many-one-red-rectilinear-st.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
