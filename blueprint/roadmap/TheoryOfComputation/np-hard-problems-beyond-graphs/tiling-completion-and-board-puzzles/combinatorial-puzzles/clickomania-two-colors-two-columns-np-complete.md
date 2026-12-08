# CLICKOMANIA WITH TWO COLORS AND TWO COLUMNS is NP-complete

The decision problem CLICKOMANIA WITH TWO COLORS AND TWO COLUMNS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CLICKOMANIA with two colors and two columns belongs to NP](clickomania-two-colors-two-columns-mem-n.md), and [SAT reduces to CLICKOMANIA with two colors and two columns](sat-dec-poly-many-one-red-clickomania-tw.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CLICKOMANIA WITH TWO COLORS AND TWO COLUMNS as a decision problem](clickomania-two-colors-two-columns-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CLICKOMANIA with two colors and two columns belongs to NP](clickomania-two-colors-two-columns-mem-n.md)
- [SAT reduces to CLICKOMANIA with two colors and two columns](sat-dec-poly-many-one-red-clickomania-tw.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. Adler, E. D. Demaine, A. Hesterberg, Q. Liu and M. Rudoy, "Clickomania is hard, even with two colors and columns", in J. Beineke and J. Rosenhouse (eds.), *The Mathematics of Various Entertaining Subjects, Vol. 2*, Princeton University Press (2017), doi:10.23943/princeton/9780691171920.003.0018, Theorem 1.
