# The sum map fails the pullback Haar measure identity

Let $K$ be a [number field](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers.md), let $\overline K$ be an algebraic closure of $K$, and let $X/K$ be a smooth projective geometrically connected curve of genus $g\ge 2$. Fix an embedding $\sigma\colon\overline K\hookrightarrow\mathbb C$, and put $X_{\mathbb C}=X\otimes_{K,\sigma|_K}\mathbb C$. Let $J$ be the Jacobian of $X$ and $J_{\mathbb C}$ its base change to $\mathbb C$. Choose a degree-one divisor class $D_0$ and let $j\colon X_{\mathbb C}\hookrightarrow J_{\mathbb C}$ be its Abel–Jacobi embedding. Define

$$
s\colon X_{\mathbb C}^g\to J_{\mathbb C},
\qquad s(P_1,\ldots,P_g)=j(P_1)+\cdots+j(P_g).
$$

For $1\le i\le g$, let $\pi_i\colon X_{\mathbb C}^g\to X_{\mathbb C}$ be the $i$-th projection. Let $\nu$ be the [canonical Arakelov $(1,1)$-form](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-green-function.md) on $X_{\mathbb C}$, and let $d\mu_H$ be the normalized [Haar](../../../../MeasureTheory/haar-measure/is-haar-measure.md) [probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $J_{\mathbb C}$. Interpret $s^*d\mu_H$ as the measure defined by pulling back the smooth $(g,g)$-form representing $d\mu_H$.

The measures on $X_{\mathbb C}^g$ satisfy

$$
s^*d\mu_H\ne g!\,\pi_1^*\nu\wedge\cdots\wedge\pi_g^*\nu.
$$

## Depends on

- [Integral closure of ℤ in a field and the ring of integers of a number field](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Arakelov $(1,1)$-form and Arakelov–Green function](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-green-function.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Arakelov $(1,1)$-form and Arakelov–Green function](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-green-function.md)

## Expansion

- Prove that the pulled-back form $s^*d\mu_H$ vanishes at every $(P_1,\ldots,P_g)$ with $H^0(X_{\mathbb C},\Omega^1_{X_{\mathbb C}}(-P_1-\cdots-P_g))\ne0$ (Ullmo, 1996, arXiv:alg-geom/9606017v1, §4, conclusion of the proof of Theorem 1.1).
- Prove that $H^0(X_{\mathbb C},\Omega^1_{X_{\mathbb C}}(-gP_0))\ne0$ for a Weierstrass point $P_0$ of $X_{\mathbb C}$ (stated without proof in Ullmo, 1996, arXiv:alg-geom/9606017v1, §4, conclusion of the proof of Theorem 1.1).
- Prove that $\pi_1^*\nu\wedge\cdots\wedge\pi_g^*\nu$ is strictly positive at every point of $X_{\mathbb C}^g$ (stated without proof in Ullmo, 1996, arXiv:alg-geom/9606017v1, §4, conclusion of the proof of Theorem 1.1).

## Sources

- Emmanuel Ullmo, *Positivité et discrétion des points algébriques des courbes*, Annals of Mathematics (2) 147 (1998), no. 1, 167–179, §4, conclusion of the proof of Théorème 1.1, following Lemma 4.4, <https://doi.org/10.2307/120987>.
- arXiv:alg-geom/9606017v1 (1996), read; published as Emmanuel Ullmo, *Annals of Mathematics* (2) 147 (1998), no. 1, 167–179.
