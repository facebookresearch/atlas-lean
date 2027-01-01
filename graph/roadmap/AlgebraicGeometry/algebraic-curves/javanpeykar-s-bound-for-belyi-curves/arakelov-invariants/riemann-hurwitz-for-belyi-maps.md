# Riemann–Hurwitz for a Belyi map

Let $X$ be a smooth projective connected curve of genus $g$ over $\overline{\mathbb{Q}}$ and
let $f \colon X \to \mathbb{P}^1_{\overline{\mathbb{Q}}}$ be a [Belyi map](../is-belyi-map.md)
of degree $d \ge 1$. For $t \in S = \{0,1,\infty\}$, let $F_t$ be the set of distinct points above $t$,
write $r_t = \#F_t$, and let $e_x$ be the ramification index of $f$ at $x \in F_t$.

For each $t \in S$ the indices in that fibre form a partition of $d$: they are positive integers
with $\sum_{x \in F_t} e_x = d$. The three fibres satisfy

$$
2g-2 = -2d + \sum_{t \in S} \sum_{x \in F_t} (e_x-1)
     = d-r_0-r_1-r_\infty.
$$

## Depends on

- [Genus of a smooth proper curve](../../jacobians-and-compactified-jacobians/jacobians-of-curves/genus.md)
- [Belyi map](../is-belyi-map.md)

## Proof depends on

- [A finite morphism of curves has constant degree](../belyi-s-theorem-proof/finite-morphism-of-curves-constant-degree.md)
- [Points and places over an algebraically closed field](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/curve-models-of-a-function-field/point-equiv-place.md)
- [Fibres of a finite morphism of curves and extensions of places](fibres-and-extensions-of-places.md)
- [Rationality of places over an algebraically closed field](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/complex-line-integrals-and-abel-jacobi-vectors/is-rational-of-is-curve-over.md)
- [Rationality and residue degree one](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/evaluation-at-rational-places/is-rational-iff-deg-eq-one.md)
- [The fundamental identity for places over a valuation ring](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/sum-ramification-index-mul-inertia-deg-f.md)
- [Riemann–Hurwitz for curves in characteristic zero](riemann-hurwitz-in-characteristic-zero.md)

## Sources

- A. Javanpeykar and J. Voight, [*The Belyi degree of a curve is computable*](https://jvoight.github.io/articles/belyidegree-14102018.pdf),
  in *Arithmetic Geometry: Computation and Applications*, Contemporary Mathematics 722 (2019),
  43–57. In the linked author version, see §2, pp. 2–3 (curves and Belyi maps),
  and §3, p. 6 (ramification type and equation (3.8)).
