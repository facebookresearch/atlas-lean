# Equidistribution of small points on a Cartesian power of a curve

Let $K$ be a [number field](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers.md), let $\overline K$ be an algebraic closure of $K$, and let $X/K$ be a smooth projective geometrically connected curve of genus $g\ge 2$. In the setting of [generic small points on a Cartesian power of a curve](ullmo-generic-small-points-on-cartesian-power.md), with $\omega_a$ the dualizing sheaf with Zhang's admissible metrics on the relative dualizing sheaf at every place of $K$, which at the infinite places are Arakelov's canonical metrics, fix a sequence $y_n=(x_{n,1},\ldots,x_{n,g})\in X^g(\overline K)$ given by the [generic small points lemma](ullmo-generic-small-points-on-cartesian-power.md).

Fix an embedding $\sigma\colon\overline K\hookrightarrow\mathbb C$, write $X_{\mathbb C}=X\otimes_{K,\sigma|_K}\mathbb C$, and view algebraic points as complex points through $\sigma$. For $1\le i\le g$, let $\pi_i\colon X_{\mathbb C}^g\to X_{\mathbb C}$ be the $i$-th projection. Let $\nu$ be the [canonical Arakelov $(1,1)$-form](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-green-function.md) on $X_{\mathbb C}$. For each $n$, write $O(y_n)=\operatorname{Gal}(\overline K/K)\cdot y_n$ for the finite, nonempty Galois orbit, $\#O(y_n)$ for its cardinality, and $\delta_\alpha$ for the Dirac [probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md) at $\alpha\in X_{\mathbb C}^g$.

The probability measures

$$
\frac{1}{\#O(y_n)}
\sum_{\alpha\in O(y_n)}\delta_\alpha
$$

converge weakly on $X_{\mathbb C}^g$ to

$$
\pi_1^*\nu\wedge\cdots\wedge\pi_g^*\nu.
$$

Here weak convergence means convergence of the integrals of every continuous real-valued function on $X_{\mathbb C}^g$.

## Depends on

- [Integral closure of ℤ in a field and the ring of integers of a number field](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Generic small points on a Cartesian power of a curve](ullmo-generic-small-points-on-cartesian-power.md)
- [Generic sequences of small algebraic points](generic-sequence-of-small-points.md)
- [Arakelov $(1,1)$-form and Arakelov–Green function](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-green-function.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Arithmetic varieties and hermitian vector bundles](../../../arakelov-geometry/arithmetic-variety.md)

## Proof depends on

- [Generic small points on a Cartesian power of a curve](ullmo-generic-small-points-on-cartesian-power.md)
- [Szpiro–Ullmo–Zhang arithmetic equidistribution theorem](szpiro-ullmo-zhang-equidistribution.md)
- [Line Bundle](../../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)

## Expansion

- Prove that $h_{\omega_a}$ is the uniform limit on $X(\overline K)$ of the heights $h_{\overline{\mathcal L}_n}$ of [hermitian line bundles](../../../arakelov-geometry/arithmetic-variety.md) $\overline{\mathcal L}_n$ on the minimal regular models of $X$ over finite extensions $K_n$ of $K$ (used without proof in Ullmo, 1996, arXiv:alg-geom/9606017v1, Lemma 2.1, citing S.-W. Zhang, *Admissible pairing on a curve*, 1993, Theorem 2.4).
- Prove that the [line bundle](../../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md) $\pi_1^*\Omega^1_X\otimes\cdots\otimes\pi_g^*\Omega^1_X$ on $X^g$, with the product of the canonical metrics at every infinite place, has normalized top Chern form $\pi_1^*\nu\wedge\cdots\wedge\pi_g^*\nu$ on $X_{\mathbb C}^g$ (stated without proof in Ullmo, 1996, arXiv:alg-geom/9606017v1, proof of Lemma 4.1).
- Prove that $\pi_1^*\Omega^1_X\otimes\cdots\otimes\pi_g^*\Omega^1_X$ is ample on $X^g$ (used without proof in Ullmo, 1996, arXiv:alg-geom/9606017v1, proof of Lemma 4.1).
- Prove that, at every infinite place $\sigma$ of $K$, the first Chern form of that metrized line bundle is a positive $(1,1)$-form (used without proof in Ullmo, 1996, arXiv:alg-geom/9606017v1, proof of Lemma 4.1).
- Prove that $h_{\omega_a}(P_1)+\cdots+h_{\omega_a}(P_g)\ge0$ for every $(P_1,\ldots,P_g)\in X^g(\overline K)$ (used without proof in Ullmo, 1996, arXiv:alg-geom/9606017v1, proof of Lemma 4.1).

## Sources

- Emmanuel Ullmo, *Positivité et discrétion des points algébriques des courbes*, Annals of Mathematics (2) 147 (1998), no. 1, 167–179, §4, Lemma 4.1 and its proof, <https://doi.org/10.2307/120987>.
- Shou-Wu Zhang, *Admissible pairing on a curve*, Inventiones Mathematicae 112 (1993), no. 1, 171–193, Theorem 5.6 and Corollary 5.7, <https://doi.org/10.1007/BF01232429>.
- arXiv:alg-geom/9606017v1 (1996), read; published as Emmanuel Ullmo, *Annals of Mathematics* (2) 147 (1998), no. 1, 167–179.
