# Covering number and minimum ball mass for manifold sampling

Let $M\subseteq\mathbb R^N$ be a nonempty compact smooth $k$-dimensional submanifold
without boundary, with finite reach $\tau>0$ and induced Riemannian volume $V=\operatorname{vol}_M(M)$.
Fix $0<\varepsilon<\tau/2$. Write $v_k(r)$ for the volume of an open ball of radius
$r$ in $\mathbb R^k$. Put

$$
\theta_1=\arcsin\frac{\varepsilon}{8\tau},\qquad
\theta_2=\arcsin\frac{\varepsilon}{16\tau},\qquad
\beta_1=\frac{V}{\cos^k(\theta_1)v_k(\varepsilon/4)},\qquad
\beta_2=\frac{V}{\cos^k(\theta_2)v_k(\varepsilon/8)}.
$$

For $r>0$ use the ambient Euclidean distance on $M$, so a ball in $M$ is $M\cap B_r(y)$
with $y\in M$ and $B_r(y)$ open in $\mathbb R^N$. Let $C(r)$ be the least number
of these balls covering $M$ and $P(r)$ the largest number of pairwise disjoint
such balls. For any minimum cover at radius $\varepsilon/4$, with centres
$y_1,\ldots,y_\ell$, the bounds are

$$
\ell=C(\varepsilon/4)\le P(\varepsilon/8)\le\beta_2,\qquad
\alpha=\min_{1\le i\le\ell}\frac{\operatorname{vol}_M(M\cap B_{\varepsilon/4}(y_i))}{V}
\ge\frac{1}{\beta_1}.
$$

## Depends on

- [Manifold of smoothness class n](../../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Smooth embeddings](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/smooth-embeddings/smooth-embedding.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Nearest-point fibres in a union of sample balls](nearest-point-fibres.md)
- [Riemannian volume](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)
- [Normalized Hausdorff Measure euclidean Space](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/normalized-hausdorff-measure-euclidean-s.md) for the volume of a Euclidean ball.
- [Counting measure of a measurable set](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/counting-measure.md)
- [Entropy numbers from finite covers](../../../../../Probability/high-dimensional-probability/generic-chaining-and-gaussian-processes/entropy-number-le-of-is-cover.md) for the finite-cover terminology; here the distance inequality is strict.
- [Packing number](../../../reinforcement-learning/multi-armed-bandits/optimistic-optimization/stochastic/packing-number.md) with the whole metric space $M$ as the set to pack.
- [Pairwise disjoint open balls of equal radius](../../../../../Geometry/discrete-geometry/packings-and-coverings/ball-packings-and-covered-fractions/is-ball-packing.md)

## Proof depends on

- [Volume inside a ball centred on a manifold](manifold-ball-volume.md)
- [Compactness by finite subcovers](../../../../../Topology/compactness/compact-subsets/finite-subcover.md)
- [Finite additivity of a measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md)
- [Monotonicity of a measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md)
- Doubling the radii in a maximum packing gives a cover (Niyogi, Smale and Weinberger, Lemma 5.2).

## Sources

- P. Niyogi, S. Smale and S. Weinberger, [*Finding the Homology of Submanifolds with High Confidence from Random Samples*](https://math.uchicago.edu/~shmuel/NSW1.pdf),
  *Discrete & Computational Geometry*, online edition (2006), Proposition 3.2 (OF4: constants), §5,
  minimum cover and Lemma 5.2 (OF11), estimates after Lemma 5.4 (OF12–OF13).
- Issue edition: [*Discrete & Computational Geometry* 39(1–3) (2008)](https://doi.org/10.1007/s00454-008-9053-2), Proposition 3.2 (not read; unverified).
