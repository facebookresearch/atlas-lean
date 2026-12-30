# Stochastic simulation algorithms

The direct method uses independent uniform draws for the holding time and the reaction
choice. The holding-time grid excludes zero, where the logarithm is undefined.
The strict reaction test uses a grid that excludes one. The jump-path bounds use
this strict test, whereas the grid-law results below use an inclusive test on a
grid that includes one and excludes zero.

- [Holding-time error on a finite grid](holding-time-error-on-a-finite-grid.md)
- [Total-variation error of finite-precision SSA jump paths](finite-precision-ssa-jump-paths.md)
- [«prefix»](prefix.md)
- [Grid Point](grid-point.md)
- [Prefix zero](prefix-zero.md)
- [Prefix total](prefix-total.md)
- [Prefix succ](prefix-succ.md)
- [Prefix mono](prefix-mono.md)
- [Grid Point pos](grid-point-pos.md)
- [Grid Point le one](grid-point-le-one.md)
- [Exists select](exists-select.md)
- [Select](select.md)
- [Select spec](select-spec.md)
- [Select minimal](select-minimal.md)
- [Select eq iff](select-eq-iff.md)
- [Grid Law](grid-law.md)
- [Grid Law eq card div](grid-law-eq-card-div.md)
- [Card select eq floor sub](card-select-eq-floor-sub.md)
- [Abs grid Law sub lt](abs-grid-law-sub-lt.md)
- [Tv Dist grid Law le](tv-dist-grid-law-le.md)
- [Tv Dist normalized le](tv-dist-normalized-le.md)
- [Nonneg of rel le](nonneg-of-rel-le.md)
- [Sum pos of rel le](sum-pos-of-rel-le.md)
- [Tv Dist grid Law approx le](tv-dist-grid-law-approx-le.md)
- [Sum grid Law](sum-grid-law.md)
- [Grid Law nonneg](grid-law-nonneg.md)

## Sources

- M. Giles, *Stochastic Simulation: Lecture 9* (chemical kinetics), University of Oxford (not read; unverified).
  Background on the direct method only.
