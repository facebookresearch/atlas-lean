# NON-LIVENESS OF FREE CHOICE PETRI NETS is NP-complete

NON-LIVENESS OF FREE CHOICE PETRI NETS is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Garey and Johnson (1979), [MS3]; Jones, Landweber, and Lien (1977).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [NON-LIVENESS OF FREE CHOICE PETRI NETS belongs to NP](non-liveness-of-free-choice-petri-nets-m.md), and [SAT reduces to NON-LIVENESS OF FREE CHOICE PETRI NETS](sat-dec-poly-many-one-red-non-liveness-o.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [NON-LIVENESS OF FREE CHOICE PETRI NETS as a decision problem](non-liveness-of-free-choice-petri-nets-d.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [NON-LIVENESS OF FREE CHOICE PETRI NETS belongs to NP](non-liveness-of-free-choice-petri-nets-m.md)
- [SAT reduces to NON-LIVENESS OF FREE CHOICE PETRI NETS](sat-dec-poly-many-one-red-non-liveness-o.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
