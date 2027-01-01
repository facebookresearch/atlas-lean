# The domain of a regular Sturm–Liouville operator is dense

Let $L$ be a [regular Sturm–Liouville operator](separated-boundary-operator.md) on $H_0=C([a,b],\mathbb C)$ with separated boundary conditions. For every $f\in H_0$ and every $\varepsilon>0$ there is a function $g\in C^2([a,b],\mathbb C)$ that vanishes in a neighborhood of $a$ and in a neighborhood of $b$ and satisfies $\|f-g\|_r<\varepsilon$.

Every such $g$ lies in $D(L)$, for all boundary angles $\alpha,\beta$. So $D(L)$ is dense in $H_0$.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md)
- [Continuous map](../../../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Dense subset](../../../../../Topology/topological-spaces/open-and-closed-sets/dense-subset.md)

## Proof depends on

- [Uniform polynomial approximation on a closed interval](../../../../approximation-theory/polynomial-approximation-and-interpolation/weierstrass-approximation-theorem/uniform-polynomial-approximation-on-a-closed-int.md)
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [A quintic cutoff at both endpoints](a-quintic-cutoff-at-both-endpoints.md)
- [Weighted error of cutting off an approximant](weighted-error-of-cutting-off-an-approximant.md)

## Expansion

Check the density assertion against Lemma 5.8. Approximate the real and imaginary parts separately, then choose the end intervals short enough for the weighted error estimate. Verify that both endpoint values and both first derivatives vanish, independently of the boundary angles.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS, Graduate Studies in Mathematics 140, author-hosted version, §5.4, Lemma 5.8, p. 156 (not read; unverified), for density of the domain.
- The proof given with this page is derived here.
