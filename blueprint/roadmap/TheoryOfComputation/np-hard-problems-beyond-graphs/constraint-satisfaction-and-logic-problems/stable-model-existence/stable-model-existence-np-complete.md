# STABLE MODEL EXISTENCE is NP-complete

The STABLE MODEL EXISTENCE decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [STABLE MODEL EXISTENCE belongs to NP](stable-model-existence-mem-np.md), and [SAT reduces to STABLE MODEL EXISTENCE](sat-dec-poly-many-one-red-stable-model-e.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [STABLE MODEL EXISTENCE as a decision problem](stable-model-existence-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [STABLE MODEL EXISTENCE belongs to NP](stable-model-existence-mem-np.md)
- [SAT reduces to STABLE MODEL EXISTENCE](sat-dec-poly-many-one-red-stable-model-e.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- W. Marek and M. Truszczyński, "Autoepistemic logic", Journal of the ACM 38 (1991), 588-619, doi:10.1145/116825.116836 ("it is proven that the problem of existence of stable models is NP-complete").
- M. Gelfond and V. Lifschitz, "The stable model semantics for logic programming", Logic Programming: Proceedings of the Fifth International Conference and Symposium (ICLP/SLP 1988), MIT Press, 1070-1080.
