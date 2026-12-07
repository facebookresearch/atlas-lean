# CONSISTENT 2-TERM DNF is NP-complete

The CONSISTENT 2-TERM DNF decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONSISTENT 2-TERM DNF belongs to NP](consistent-two-term-dnf-mem-np.md), and [SAT reduces to CONSISTENT 2-TERM DNF](sat-dec-poly-many-one-red-consistent-two.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CONSISTENT 2-TERM DNF as a decision problem](consistent-two-term-dnfdec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONSISTENT 2-TERM DNF belongs to NP](consistent-two-term-dnf-mem-np.md)
- [SAT reduces to CONSISTENT 2-TERM DNF](sat-dec-poly-many-one-red-consistent-two.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- L. Pitt and L. G. Valiant, "Computational limitations on learning from examples", Journal of the ACM 35(4) (1988), 965-984, doi:10.1145/48014.63140 (disjunctions of two monomials, i.e. 2-term DNF, cannot be learned by 2-term DNF hypotheses unless RP = NP; the reduction shows that deciding whether some 2-term DNF is consistent with given examples is NP-complete).
- S. Ghoshal and R. Saket, "Hardness of learning DNFs using halfspaces", arXiv:1911.06358 (Section 1: "it is NP-hard to properly learn a t-term DNF [PV88], for any t ≥ 2").
