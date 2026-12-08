# THIRD NORMAL FORM TEST is NP-complete

The decision problem [THIRD NORMAL FORM TEST](third-normal-form-test-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [THIRD NORMAL FORM TEST belongs to NP](third-normal-form-test-mem-np.md), and [SAT reduces to THIRD NORMAL FORM TEST](sat-dec-poly-many-one-red-third-normal-f.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Third Normal Form Test Dec](third-normal-form-test-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [THIRD NORMAL FORM TEST belongs to NP](third-normal-form-test-mem-np.md)
- [SAT reduces to THIRD NORMAL FORM TEST](sat-dec-poly-many-one-red-third-normal-f.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. H. Jou and P. C. Fischer, "The complexity of recognizing 3NF relation schemes", Information Processing Letters 14 (1982), 187-190, doi:10.1016/0020-0190(82)90034-5.
- J. Demetrovics, G. Hencsey, L. Libkin and I. Muchnik, "Normal form relation schemes: a new characterization", Acta Cybernetica 10 (1992), 141-153 ("recognizing 3NF is NP-complete in the case of relation schemes", citing Jou and Fischer).
