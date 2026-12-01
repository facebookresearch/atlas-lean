# UNIFICATION WITH COMMUTATIVE OPERATORS is NP-complete

The decision problem UNIFICATION WITH COMMUTATIVE OPERATORS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNIFICATION WITH COMMUTATIVE OPERATORS belongs to NP](unification-with-commutative-operators-m.md), and [SAT reduces to UNIFICATION WITH COMMUTATIVE OPERATORS](sat-dec-poly-many-one-red-unification-wi-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Unification With Commutative Operators Dec](unification-with-commutative-operators-d.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNIFICATION WITH COMMUTATIVE OPERATORS belongs to NP](unification-with-commutative-operators-m.md)
- [SAT reduces to UNIFICATION WITH COMMUTATIVE OPERATORS](sat-dec-poly-many-one-red-unification-wi-2.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [AN16] UNIFICATION WITH COMMUTATIVE OPERATORS (credited there to R. Sethi, private communication, 1977).
- F. Baader and W. Snyder, "Unification theory", in *Handbook of Automated Reasoning*, vol. I, Elsevier (2001), 445-533, doi:10.1016/B978-044450813-3/50010-2, Section 3.4 (commutativity `C_f`: unification with constants is NP-complete; the hardness result is the one in Garey and Johnson, attributed to Sethi).
