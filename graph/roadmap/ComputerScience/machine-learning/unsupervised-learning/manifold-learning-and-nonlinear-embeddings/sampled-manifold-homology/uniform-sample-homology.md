# Niyogi-Smale-Weinberger sample bound for homology recovery

Let $M\subseteq\mathbb R^N$ be a nonempty compact smooth $k$-dimensional submanifold
without boundary of finite reach $\tau>0$ and condition number $1/\tau$.
Choose $0<\varepsilon<\tau/2$ and $0<\delta<1$. Let $\operatorname{vol}_M$ be
the induced Riemannian volume measure, $V=\operatorname{vol}_M(M)$ its total mass
and $v_k(r)$ the volume of an open Euclidean $r$-ball in $\mathbb R^k$.
Use the two volume ratios

$$
\beta_1=\frac{V}{\cos^k(\arcsin(\varepsilon/(8\tau)))\,v_k(\varepsilon/4)},\qquad
\beta_2=\frac{V}{\cos^k(\arcsin(\varepsilon/(16\tau)))\,v_k(\varepsilon/8)}.
$$

Draw $x_1,\ldots,x_n$ independently with common law $\operatorname{vol}_M/V$ on
$M$, and put $U=\bigcup_{i=1}^n B_\varepsilon(x_i)$ using open ambient balls.
If the number of draws satisfies

$$
n>\beta_1\bigl(\log\beta_2+\log(1/\delta)\bigr)
$$

with natural logarithms, then the probability of $\varepsilon/2$-density satisfies

$$
\Pr\!\left(\forall p\in M,\ \min_{1\le i\le n}\|p-x_i\|<\varepsilon/2\right)>1-\delta.
$$

On this event $U$ deformation retracts onto $M$ and the singular homology groups
satisfy $H_j(U)\cong H_j(M)$ for all $j\ge 0$ with the same coefficients.

## Depends on

- [Manifold of smoothness class n](../../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Smooth embeddings](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/smooth-embeddings/smooth-embedding.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Nearest-point fibres in a union of sample balls](nearest-point-fibres.md)
- [Riemannian volume](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)
- [Normalized Hausdorff Measure euclidean Space](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/normalized-hausdorff-measure-euclidean-s.md) for the volume of a Euclidean ball.
- [Counting measure of a measurable set](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/counting-measure.md)
- [Covering number and minimum ball mass for manifold sampling](covering-number-and-ball-mass.md) for $\beta_1,\beta_2$.
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Good pair $(X, A)$: a nonempty closed subspace $A$ of a topological space $X$ that is a deformation retract of some neighbourhood of $A$ in $X$](../../../../../Topology/algebraic-topology/homology-cohomology/singular-homology/good-pair.md) for the convention on deformation retracts.
- [Homotopy of continuous maps](../../../../../Topology/algebraic-topology/homotopy-theory/homotopy.md)
- [Singular homology functor](../../../../../Topology/algebraic-topology/homology-cohomology/singular-homology-functor.md)

## Proof depends on

- [Covering number and minimum ball mass for manifold sampling](covering-number-and-ball-mass.md)
- [Countable subadditivity of a measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Linear lower bound for the exponential](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md)
- The finite-cover hitting estimate in Niyogi, Smale and Weinberger, §5, proof of Lemma 5.1.
- [Deformation retraction from a dense manifold sample](dense-sample-retraction.md)

## Sources

- P. Niyogi, S. Smale and S. Weinberger, [*Finding the Homology of Submanifolds with High Confidence from Random Samples*](https://math.uchicago.edu/~shmuel/NSW1.pdf),
  *Discrete & Computational Geometry*, online edition (2006), §§2–3 (OF3–OF4: sampling law, Propositions 3.1 and 3.2,
  their combination and Theorem 3.1); §5 (OF10–OF13: miss probability in the proof of Lemma 5.1 and the two estimates following Lemma 5.4); §7.3.2, Remark 1 (OF22: retraction in the noise-free theorem).
- Issue edition: [*Discrete & Computational Geometry* 39(1–3) (2008)](https://doi.org/10.1007/s00454-008-9053-2), Propositions 3.1 and 3.2 and Theorem 3.1 (not read; unverified).
