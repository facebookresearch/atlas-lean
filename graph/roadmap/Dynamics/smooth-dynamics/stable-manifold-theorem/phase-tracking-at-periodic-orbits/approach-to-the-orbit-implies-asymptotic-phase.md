# Approach to a hyperbolic periodic orbit entails exponential tracking with a phase

Let $\Gamma$ be the orbit of a nonconstant $T$-periodic solution $q$ of an autonomous $C^k$ field, $k\ge1$, with hyperbolic transverse return derivative. Then $W^+(\Gamma)=M^+(\Gamma)$ and $W^-(\Gamma)=M^-(\Gamma)$. In particular, if a solution exists for all forward time and its distance to $\Gamma$ tends to zero, some **fixed** $\theta$ and some $c>0$ give $\|\Phi(t,x)-q(t+\theta)\|=O(e^{-ct})$ as $t\to+\infty$. In backward time the analogous bound is $O(e^{-c|t|})$. Distance tending to zero alone does not specify $\theta$ in advance. This result does not say that all nearby solutions approach the orbit.

## Depends on

- [Return time to a transversal hypersurface](../../period-functions-and-limit-cycles-of-planar-syst/melnikov-integrals-for-periodic-orbits/return-time-to-a-transversal-hypersurface.md)
- [Monodromy matrix, Floquet multipliers and Floquet exponents](../../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)
- [Fixed-phase and whole-orbit exponential tracking sets](exponential-tracking-at-a-fixed-phase.md)
- [Hyperbolic linear map](../is-hyperbolic-linear.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Euclidean space $\mathbb{R}^n$ for local stable and unstable sets](../e.md)

## Proof depends on

- [The stable and unstable manifolds of the orbit are invariant unions of phase fibers](transport-of-the-phase-fibers.md): tracking a phase implies approach to the orbit because the comparison point lies on it. For the converse start sufficiently far along the approaching trajectory, so that the tail remains in a neighborhood of the orbit.
- [Local fixed-phase fibers are tangent to the contracting or expanding directions](local-fibers-and-their-tangent-spaces.md): on a transverse section the approaching tail lies on the stable branch of the return map (use the unstable branch in reversed time). Return iterates are indexed by the number of crossings, not by a prescribed elapsed time; identifying the flow saturation with the union of fixed-phase fibers is a further step.

## Expansion

Attach the section argument used in the converse of Theorem 12.9, p. 321. If reconstructing a fixed time shift by summing errors in successive return times, supply that estimate separately: Teschl identifies the section branch with the stable or unstable manifold of the return map but does not give an accumulated-return-time bound here.

## Related topics

- [Asymptotic phase map and Winfree isochrons of a neural limit-cycle oscillator](../../../../Biology/mathematical-neuroscience/neural-fields-rate-networks-and-oscillators/mean-field-limits-and-neural-fields/macroscale-brain-networks/neural-phase-reduction/asymptotic-phase-and-winfree-isochrons.md): for a hyperbolically attracting neural oscillator the phase map is defined on a whole basin; the assertion here also applies to the stable and unstable sets of a saddle periodic orbit.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=332), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §12.3, Theorem 12.9, p. 321, (12.21)–(12.25); the elementary bound on distance to a nonempty set is [the point-to-set inequality](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDistance.lean#L502 "Metric.infDist_le_dist_of_mem").
