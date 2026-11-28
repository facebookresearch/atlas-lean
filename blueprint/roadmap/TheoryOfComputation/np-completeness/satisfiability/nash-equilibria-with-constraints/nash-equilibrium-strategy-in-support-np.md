# NASH EQUILIBRIUM WITH A GIVEN STRATEGY IN THE SUPPORT is NP-complete

NASH EQUILIBRIUM WITH A GIVEN STRATEGY IN THE SUPPORT is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Conitzer and Sandholm (2008); Gilboa and Zemel (1989); Bilò and Mavronicolas (2021).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [NASH EQUILIBRIUM WITH A GIVEN STRATEGY IN THE SUPPORT belongs to NP](nash-equilibrium-strategy-in-support-mem.md), and [SAT reduces to NASH EQUILIBRIUM WITH A GIVEN STRATEGY IN THE SUPPORT](sat-dec-poly-many-one-red-nash-equilibri-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [NASH EQUILIBRIUM WITH A GIVEN STRATEGY IN THE SUPPORT as a decision problem](nash-equilibrium-strategy-in-support-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [NASH EQUILIBRIUM WITH A GIVEN STRATEGY IN THE SUPPORT belongs to NP](nash-equilibrium-strategy-in-support-mem.md)
- [SAT reduces to NASH EQUILIBRIUM WITH A GIVEN STRATEGY IN THE SUPPORT](sat-dec-poly-many-one-red-nash-equilibri-4.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)
