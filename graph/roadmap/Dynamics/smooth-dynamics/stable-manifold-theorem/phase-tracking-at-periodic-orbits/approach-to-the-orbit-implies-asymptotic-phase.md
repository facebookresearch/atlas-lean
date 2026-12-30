# Approach to a hyperbolic periodic orbit entails exponential tracking with a phase

Let $\Gamma$ be the orbit of a nonconstant $T$-periodic solution $q$ of an autonomous $C^k$ field, $k\ge1$, with hyperbolic transverse return derivative. Then $W^+(\Gamma)=M^+(\Gamma)$ and $W^-(\Gamma)=M^-(\Gamma)$. In particular, if a solution exists for all forward time and its distance to $\Gamma$ tends to zero, some **fixed** $\theta$ and some $c>0$ give $\|\Phi(t,x)-q(t+\theta)\|=O(e^{-ct})$ as $t\to+\infty$. In backward time the analogous bound is $O(e^{-c|t|})$. Distance tending to zero alone does not specify $\theta$ in advance. This result does not say that all nearby solutions approach the orbit.

## Depends on

- [Return time to a transversal hypersurface](../../period-functions-and-limit-cycles-of-planar-syst/melnikov-integrals-for-periodic-orbits/return-time-to-a-transversal-hypersurface.md)
- [Monodromy matrix, Floquet multipliers and Floquet exponents](../../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)
- [Fixed-phase exponential tracking set](fixed-phase-tracking-set.md)
- [Whole-orbit exponential tracking set](whole-orbit-tracking-set.md)
- [Points whose trajectory approaches an orbit](orbit-approach-set.md)
- [Hyperbolic linear map](../is-hyperbolic-linear.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Euclidean space $\mathbb{R}^n$ for local stable and unstable sets](../e.md)

## Proof depends on

- [The stable and unstable manifolds of the orbit are invariant unions of phase fibers](transport-of-the-phase-fibers.md)
- [Local fixed-phase fibers are tangent to the contracting or expanding directions](local-fibers-and-their-tangent-spaces.md)
- [Distance to a set compared with distance to a member](../../../../Topology/metric-spaces/hausdorff-distance-between-sets/distance-to-a-set-compared-with-distance-to-a-member.md)
- [Geometrically bounded steps give a Cauchy sequence](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometrically-bounded-steps-give-a-cauchy-sequence.md)
- [Distance to the limit from geometrically bounded steps](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/distance-to-the-limit-from-geometrically-bounded-steps.md)

## Expansion

Remaining results: the local stable or unstable branch criterion on a transverse section; geometric decay of the return-time errors $t_{n+1}-t_n-T$; convergence of the corrected crossing times $t_n-nT$ with a geometric error bound; and exponential tracking between returns. Here $t_n$ denotes elapsed time in the chosen direction at the $n$th iterate of the section return near time $T$.

## Related topics

- [Asymptotic phase map and Winfree isochrons of a neural limit-cycle oscillator](../../../../Biology/mathematical-neuroscience/neural-fields-rate-networks-and-oscillators/mean-field-limits-and-neural-fields/macroscale-brain-networks/neural-phase-reduction/asymptotic-phase-and-winfree-isochrons.md): for a hyperbolically attracting neural oscillator the phase map is defined on a whole basin; the assertion here also applies to the stable and unstable sets of a saddle periodic orbit.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, author’s preliminary version, AMS Graduate Studies in Mathematics 140, §12.3, (12.21)–(12.25), pp. 320–321, especially Theorem 12.9 and its proof, p. 321.
- Mathlib, [`Metric.infDist_le_dist_of_mem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDistance.lean#L502-L504), [pseudometric hypothesis](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDistance.lean#L459) and [point-to-set distance](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDistance.lean#L463-L481).
