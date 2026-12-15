# The sum map fails the pullback Haar measure identity

Let $K$ be a number field, let $\overline K$ be an algebraic closure of $K$, and let $X/K$ be a smooth projective geometrically connected curve of genus $g\ge 2$. Fix an embedding $\sigma\colon\overline K\hookrightarrow\mathbb C$, and put $X_{\mathbb C}=X\otimes_{K,\sigma|_K}\mathbb C$. Let $J$ be the [Jacobian](../../../algebraic-curves/jacobians-of-curves/jacobian.md) of $X$ and $J_{\mathbb C}$ its base change to $\mathbb C$. Choose a degree-one divisor class $D_0$ and let $j\colon X_{\mathbb C}\hookrightarrow J_{\mathbb C}$ be its [Abel–Jacobi embedding](../../../algebraic-curves/jacobians-of-curves/of-curve.md). Define

$$
s\colon X_{\mathbb C}^g\to J_{\mathbb C},
\qquad s(P_1,\ldots,P_g)=j(P_1)+\cdots+j(P_g).
$$

For $1\le i\le g$, let $\pi_i\colon X_{\mathbb C}^g\to X_{\mathbb C}$ be the $i$-th projection. Let $\nu$ be the [canonical Arakelov $(1,1)$-form](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-green-function.md) on $X_{\mathbb C}$, and let $d\mu_H$ be the normalized [Haar](../../../../MeasureTheory/haar-measure/is-haar-measure.md) probability measure on $J_{\mathbb C}$. Interpret $s^*d\mu_H$ as the measure defined by pulling back the smooth $(g,g)$-form representing $d\mu_H$.

The measures on $X_{\mathbb C}^g$ satisfy

$$
s^*d\mu_H\ne g!\,\pi_1^*\nu\wedge\cdots\wedge\pi_g^*\nu.
$$

More precisely, for every tuple $P=(P_1,\ldots,P_g)$ such that

$$
H^0\!\left(X_{\mathbb C},
\Omega^1_{X_{\mathbb C}}(-P_1-\cdots-P_g)\right)\ne 0,
$$

the pulled-back top form vanishes at $P$, whereas $\pi_1^*\nu\wedge\cdots\wedge\pi_g^*\nu$ is everywhere strictly positive. Here $\Omega^1_{X_{\mathbb C}}$ is the canonical sheaf of differentials and $H^0$ denotes its space of global sections after the indicated divisor twist. Such tuples include $(P_0,\ldots,P_0)$ for a Weierstrass point $P_0$ of $X_{\mathbb C}$.

## Depends on

- [Jacobian of a smooth proper curve](../../../algebraic-curves/jacobians-of-curves/jacobian.md)
- [Abel–Jacobi map](../../../algebraic-curves/jacobians-of-curves/of-curve.md)
- [Arakelov $(1,1)$-form and Arakelov–Green function](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-green-function.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)

## Proof depends on

- [Arakelov $(1,1)$-form and Arakelov–Green function](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-green-function.md)
- Ullmo, §4, conclusion of the proof of Theorem 1.1: translation-invariant differentials on the Jacobian, their pullbacks under $s$, and the resulting vanishing of the pulled-back Haar form.
- Ullmo, §4, conclusion of the proof of Theorem 1.1: the Weierstrass-point example and the everywhere strict positivity of the product Arakelov form.

## Expansion

Define a number field: a finite field extension of $\mathbb Q$.

Proof inputs: the translation-invariant differential and pullback computations, the existence and vanishing property of a Weierstrass point, and the strict positivity of the Arakelov form, as invoked in Ullmo, §4, conclusion of the proof of Theorem 1.1.

## Sources

- Emmanuel Ullmo, *Positivité et discrétion des points algébriques des courbes*, Annals of Mathematics (2) 147 (1998), no. 1, 167–179, §4, conclusion of the proof of Théorème 1.1, following Lemma 4.4, <https://doi.org/10.2307/120987>.
