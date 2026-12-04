# Integer-quotient lifts model degree-one circle maps equivariantly

For the real circle T=R/Z with continuous compact-open mapping spaces, let L consist of continuous F:R→R with F(t+1)=F(t)+1. The integer-translation quotient L/Z is homeomorphic to the space of degree-one continuous maps T→T. With positive domain convention a⋅f(t)=f(t+a), the averaged-lift deformation H_s(F)(t)=t+(1−s)(F(t)−t)+s integral_0^1(F(r)−r)dr is jointly continuous, integer-equivariant and circle-equivariant, and retracts onto the rotation circle. It restricts to orientation-preserving smooth diffeomorphisms in the smooth compact-open topology. The corresponding source simplicial/coherent mapping-space and Borel model comparisons are part of the producer.

## Proof sketch

Locally uniformly close maps admit a principal logarithm of f'/f on an open arc, yielding continuous local lifts; thus L/Z has the compact-open degree-one mapping-space topology. The mean is a bounded linear functional on periodic deviations, so the homotopy is jointly continuous and descends under integers. For domain rotation g_a(t)=a+g(t+a), the mean is a+m(F), which proves equivariance. For a smooth positive lift, H_s'(F)=(1−s)F'+s is positive, so the homotopy remains in Diff^+. Transport the continuous circle-action and Borel object to the source's coherent simplicial action model. The model transport uses the definition of coherent actions and direct preservation of products/mapping objects under the continuous/simplicial comparison; it does not use the already-computed Borel object as a prerequisite. The Borel quotient comparison is downstream in the orbit/fixed-point producer. The continuous/simplicial comparison is a comparison of derived mapping spaces: take the actual CW/cofibrant circle domain and fibrant target in the chosen convenient topological model. The compact-open/uniform circle-map space is identified with that derived mapping model under these hypotheses. Do not assert preservation of arbitrary raw mapping objects or strict actions merely from a Quillen equivalence.

## Depends on

- [Coherent infinity-group actions on spaces](coherent-group-action-on-space.md)
- [The circle infinity-group and its delooping](circle-infinity-group-model.md)

## Expansion

Supply the actual continuous/simplicial/coherent circle-group and mapping-space comparison for the source implementation. The complete continuous proof is checked; no native or source-model implementation is claimed from it alone.

## Sources

- TV15 Theorem2.18 proof, printed p42
- Independently checked derived proof: degree-one-compact-open-equivariant-contraction.md

- Bertrand Toën and Gabriele Vezzosi, *Caractères de Chern, traces équivariantes et géométrie algébrique dérivée*, Selecta Mathematica 21 (2015), 449–554, DOI 10.1007/s00029-014-0158-6 — [fixed checked author edition](https://arxiv.org/pdf/0903.3292v2).
- Marc Hoyois, Sarah Scherotzke and Nicolò Sibilla, *Higher traces, noncommutative motives, and the categorified Chern character*, Advances in Mathematics (2017), DOI 10.1016/j.aim.2017.01.008 — [fixed checked edition](https://arxiv.org/pdf/1511.03589v3).
