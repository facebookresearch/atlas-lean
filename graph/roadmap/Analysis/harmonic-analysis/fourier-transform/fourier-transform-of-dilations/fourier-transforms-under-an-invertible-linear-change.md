# Fourier transforms under an invertible linear change of variables

Let $f:\mathbb R^n\to\mathbb C$ be integrable with respect to Lebesgue measure $m$, and let $T:\mathbb R^n\to\mathbb R^n$ be a bijective real linear map. Use the angular-frequency integrals

$$
(\mathcal F_\pm f)(\xi)=(2\pi)^{-n/2}\int_{\mathbb R^n}
                 e^{\pm i\langle x,\xi\rangle}f(x)\,dm(x),
$$

where the minus sign gives the forward transform and the plus sign gives the inverse transform. For either sign and every $\xi\in\mathbb R^n$,

$$
\bigl(\mathcal F_\pm(f\circ T)\bigr)(\xi)
=\frac{1}{|\det T|}\,(\mathcal F_\pm f)\bigl((T^{-1})^*\xi\bigr).
$$

Here $(T^{-1})^*$ denotes the adjoint of the inverse map for the Euclidean inner product.

## Expansion

Statement prerequisites:

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Determinant of a linear map](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Fourier integral at an inverse continuous character](../../continuous-character-fourier-integrals/fourier-integral.md): use the character with angular frequency $\xi$ or its inverse, and Driver’s normalization of volume.

Proof prerequisites:

- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): substitute $y=Tx$ in the Fourier integral.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part I](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=698), UC San Diego lecture notes, June 9, 2003, Chapter 32, Notation 32.1, printed p. 683; §32.1, Definition 32.2, (32.2)–(32.3), and Theorem 32.3(5), printed p. 684; linear substitution in the proof, printed p. 685.

## Related topics

- [Fourier transform of a dilation](fourier-comp-mul-left.md): the one-dimensional scalar dilation case.
