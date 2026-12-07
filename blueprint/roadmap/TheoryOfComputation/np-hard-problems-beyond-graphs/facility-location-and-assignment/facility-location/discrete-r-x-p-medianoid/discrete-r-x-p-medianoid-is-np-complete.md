# DISCRETE (r|X_p)-MEDIANOID is NP-complete

The decision problem [DISCRETE (r|X_p)-MEDIANOID](competitive-location-medianoid-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DISCRETE (r|X_p)-MEDIANOID belongs to NP](competitive-location-medianoid-mem-np.md), and [SAT reduces to DISCRETE (r|X_p)-MEDIANOID](sat-dec-poly-many-one-red-competitive-lo.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Competitive Location Medianoid Dec](competitive-location-medianoid-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DISCRETE (r|X_p)-MEDIANOID belongs to NP](competitive-location-medianoid-mem-np.md)
- [SAT reduces to DISCRETE (r|X_p)-MEDIANOID](sat-dec-poly-many-one-red-competitive-lo.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. L. Hakimi, "On locating new facilities in a competitive environment", European Journal of Operational Research 12 (1983), 29-35, doi:10.1016/0377-2217(83)90180-7.
- A. Lazar and A. Tamir, "Improved algorithms for some competitive location centroid problems on paths, trees and graphs", Algorithmica 66 (2013), 615-640, doi:10.1007/s00453-012-9655-1.
