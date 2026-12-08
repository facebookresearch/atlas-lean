# TWO-MACHINE OPEN SHOP WITH TWO DELAY VALUES is NP-complete

The decision problem TWO-MACHINE OPEN SHOP WITH TWO DELAY VALUES belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO-MACHINE OPEN SHOP WITH TWO DELAY VALUES belongs to NP](two-machine-open-shop-two-delay-values-m.md), and [SAT reduces to TWO-MACHINE OPEN SHOP WITH TWO DELAY VALUES](sat-dec-poly-many-one-red-two-machine-op-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-MACHINE OPEN SHOP WITH TWO DELAY VALUES as a decision problem](two-machine-open-shop-two-delay-values-d.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO-MACHINE OPEN SHOP WITH TWO DELAY VALUES belongs to NP](two-machine-open-shop-two-delay-values-m.md)
- [SAT reduces to TWO-MACHINE OPEN SHOP WITH TWO DELAY VALUES](sat-dec-poly-many-one-red-two-machine-op-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- W. Yu, *The two-machine flow shop problem with delays and the one-machine total tardiness problem*, PhD thesis, Technische Universiteit Eindhoven (1996), Chapter 2, Section 2.5, Theorem 4 (pp. 13-16).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück (online tables), class "Open-shop problems with transportation delays" (records the problem `O2|tᵢ ∈ {T₁, T₂}|Cmax` as minimal NP-hard in the strong sense, citing Yu (1996)).
