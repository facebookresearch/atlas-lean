# Seiden: Harmonic++ online bin packing

Seiden designed Harmonic++, an online bin-packing algorithm in the super-harmonic framework with item classes and weighting functions optimized by computer-assisted analysis, and proved that its asymptotic competitive ratio is at most 1.58889.

**Theorem (Seiden, 2002).** In online bin packing, items with sizes in $(0, 1]$ arrive one at a time and must be placed irrevocably into bins of capacity $1$ on arrival; for an algorithm $A$, the asymptotic competitive ratio is $R_A^{\infty} = \limsup_{n \to \infty} \sup_{L : \mathrm{OPT}(L) = n} A(L)/n$, where $\mathrm{OPT}(L)$ is the minimum number of bins. The algorithm Harmonic++, a super-harmonic algorithm (it classifies items into finitely many size classes, reserves space for small items in bins of large items according to fixed parameters, and packs each class harmonically) with parameters chosen by computer-assisted optimization, satisfies $R^{\infty}_{\mathrm{Harmonic++}} \le 1.58889$. The source also shows that the earlier algorithm Harmonic+1 has $R^{\infty}_{\mathrm{Harmonic+1}} \ge 1.59217$.

## Expansion

The analysis distinguishes finitely many cases. In each case an item has a weight depending only on its class, except in the class of the smallest items, where the weight is proportional to the size (one common positive weight would allow arbitrarily large weight in a single bin). The weights are chosen so that the number of bins used by the algorithm is at most the total weight for the case that occurs, plus a constant. The asymptotic ratio is then bounded through the total weight of a set of items fitting into a single bin, a knapsack-type problem over the item classes, which Seiden reduces to a finite family of mixed-integer programs and solves with computer assistance for the optimized parameters.

Key unstated prerequisites needed before this node is ready for formalization:

- Online bin packing and asymptotic competitive ratio.
- Harmonic-type algorithms and the weighting-function method.
- Bounding the maximum weight packable into one bin via finite optimization.

## Depends on

- [Deterministic online bin packing algorithms](online-bin-packing-model.md)

## Proof depends on

- [Deterministic online bin packing algorithms](online-bin-packing-model.md)

## Sources

- S. S. Seiden, “On the online bin packing problem”, *Journal of the ACM* 49(5) (2002), 640–671, [doi:10.1145/585265.585269](https://doi.org/10.1145/585265.585269) (main results as stated in the abstract: Harmonic++ has asymptotic performance ratio at most 1.58889, and Harmonic+1 has ratio at least 1.59217).
