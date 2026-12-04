# The rotation quotient of degree-one circle self-maps is contractible

Let Map_id(S^1,S^1) be the degree-one component of the mapping space, equipped with the action of S^1 by rotating the domain. Its homotopy-orbit space is contractible. The inclusion of the circle of rotations into degree-one maps is an equivariant homotopy equivalence, with the compatible translation convention; the sign of the rotation convention is included in that equivariance.

## Proof sketch

For a degree-one map f, choose a lift F:R→R with F(t+1)=F(t)+1 and put g(t)=F(t)−t, a continuous1-periodic function. Let m(F)=integral_0^1 g(t)dt. The circle element m(F) modZ is independent of the chosen lift. Define H_s(F)(t)=t+(1−s)g(t)+s m(F). It descends to a continuous homotopy through degree-one circle maps, fixes the rotations, and retracts onto them. For the domain action f(t)↦f(t+a), the lifted deviation is g_a(t)=a+g(t+a), so m(F_a)=a+m(F) and H_s(F_a)(t)=H_s(F)(t+a). Hence this deformation is equivariant for the corresponding translation action. The Borel quotient of the free transitive rotation orbit is contractible. TV15 Theorem2.18 states the equivariant equivalence and quotient; the averaged-lift argument makes its equivariance explicit.

## Depends on

- [Integer-quotient lifts model degree-one circle maps equivariantly](coherent-actions-and-source-models/degree-one-mapping-lifts-and-source-model.md)
- [Homotopy orbits and fixed points of coherent group spaces](coherent-actions-and-source-models/space-orbits-fixed-points-and-model-comparison.md)

## Sources

- TV15 Theorem 2.18 proof, printed p.42

- Bertrand Toën and Gabriele Vezzosi, *Caractères de Chern, traces équivariantes et géométrie algébrique dérivée*, Selecta Mathematica 21 (2015), 449–554, DOI 10.1007/s00029-014-0158-6 — [fixed checked author edition](https://arxiv.org/pdf/0903.3292v2).
- Marc Hoyois, Sarah Scherotzke and Nicolò Sibilla, *Higher traces, noncommutative motives, and the categorified Chern character*, Advances in Mathematics (2017), DOI 10.1016/j.aim.2017.01.008 — [fixed checked edition](https://arxiv.org/pdf/1511.03589v3).
