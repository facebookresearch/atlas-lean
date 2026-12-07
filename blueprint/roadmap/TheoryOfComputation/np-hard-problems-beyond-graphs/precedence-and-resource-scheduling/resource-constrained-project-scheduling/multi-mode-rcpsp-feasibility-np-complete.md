# MULTI-MODE RCPSP FEASIBILITY (NONRENEWABLE RESOURCES) is NP-complete

The decision problem MULTI-MODE RCPSP FEASIBILITY (NONRENEWABLE RESOURCES) is NP-complete: it
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Kolisch and Drexl (1997); Hartmann (2001).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTI-MODE RCPSP FEASIBILITY (NONRENEWABLE RESOURCES) belongs to NP](multi-mode-rcpsp-feasibility-mem-np.md), and [SAT reduces to MULTI-MODE RCPSP FEASIBILITY (NONRENEWABLE RESOURCES)](sat-dec-poly-many-one-red-multi-mode-rcp.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MULTI-MODE RCPSP FEASIBILITY (NONRENEWABLE RESOURCES)](multi-mode-rcpsp-feasibility-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTI-MODE RCPSP FEASIBILITY (NONRENEWABLE RESOURCES) belongs to NP](multi-mode-rcpsp-feasibility-mem-np.md)
- [SAT reduces to MULTI-MODE RCPSP FEASIBILITY (NONRENEWABLE RESOURCES)](sat-dec-poly-many-one-red-multi-mode-rcp.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
