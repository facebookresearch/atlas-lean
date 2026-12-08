# Positivity of the convexity modulus

A nonzero real or complex Banach space $E$ is uniformly convex if and only if
its closed-ball modulus satisfies $\delta_E(\varepsilon)>0$ for every
$0<\varepsilon\le2$.

## Proof sketch

A uniform convexity bound on the sphere implies a uniform bound on closed-ball
pairs, by the sphere-to-ball lemma (applied to the underlying real normed
space in the complex case). A positive lower bound on all the deficits gives
positivity of their infimum. Conversely, a positive infimum bounds every
admissible sphere pair, giving the sphere condition with gap
$2\delta_E(\varepsilon)$. Distances greater than $2$ are impossible on the unit
sphere.

## Depends on

- [The closed-ball convexity modulus](modulus-of-convexity.md)
- [Uniform convexity](uniformly-convex-banach-space.md)

## Sources

- M. Budzyńska, T. Kuczumow and S. Reich, [Uniform asymptotic normal structure, the uniform semi-Opial property, and fixed points of asymptotically regular uniformly Lipschitzian semigroups. Part II](https://www.maths.tcd.ie/EMIS/journals/HOA/AAA/Volume3_3-4/263.pdf), *Abstract and Applied Analysis*, §2, printed p. 248 (uniform convexity is characterized by the characteristic
of convexity being zero, i.e. the modulus has no positive zero on $[0,2]$).
- The mathlib Community, [`exists_forall_closed_ball_dist_add_le_two_sub`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Uniform.lean#L53-L59) at the pinned revision (sphere-to-ball implication).
