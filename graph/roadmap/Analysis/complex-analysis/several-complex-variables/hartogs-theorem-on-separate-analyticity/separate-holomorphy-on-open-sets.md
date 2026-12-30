# Separate holomorphy on open sets

Let $n\ge 2$ be an integer, $V\subseteq\mathbb C^n$ open and $H:V\to\mathbb C$. Suppose that, for each coordinate, fixing all the other coordinates gives a holomorphic function on the open set of values of that coordinate for which the tuple belongs to $V$. Then $H$ is jointly holomorphic: it is complex Fréchet differentiable at every point of $V$. Neither continuity nor local boundedness of $H$ is assumed.

## Depends on

- [Topological space](../../../../Topology/topological-spaces/topological-space.md): open sets.
- [Holomorphic function](../../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md): holomorphy on the one-variable sections.
- [Fréchet differentiability at a point](../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/differentiability-at-a-point.md): the conclusion uses the field $\mathbb C$.

## Proof depends on

- [Baire category theorem for completely pseudometrizable spaces](../../../../Topology/general-topology/baire-category-theorem.md)
- [Taylor series of a holomorphic function on an open disc](../../cauchy-theory/cauchy-integral-theorem-and-formula/taylor-series-on-open-disc.md)
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../cauchy-theory/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)
- [Weierstrass convergence theorem in several variables](../locally-uniform-limits-of-holomorphic-functions/differentiable-on-of-tendsto-locally-uni.md)
- [Holomorphy and the coordinate Cauchy–Riemann equations on an open set](../regularity-of-holomorphic-functions-of-several-v/holomorphy-and-the-coordinate-cauchy-riemann-equations-on-an-open-set.md)

## Expansion

Attach the local Osgood lemma for bounded separately holomorphic functions on polydiscs, the dense open set of joint holomorphy and the uniform root estimate for the Taylor coefficients used to extend joint holomorphy from a smaller product. Include the induction in the number of coordinates. The sections here need not extend beyond $V$.

## Related topics

- [Hartogs' theorem on separate analyticity](hartogs-separate-analyticity.md): the whole-space case, with entire coordinate sections.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=14), v4.5 (December 9, 2026), §1.1, Definition 1.1.2 and its footnote on Hartogs’ theorem, p. 14, and the equivalent coordinate Cauchy–Riemann condition preceding Proposition 1.1.3, p. 15.
- Harold P. Boas, [*Lecture notes on several complex variables*](https://haroldpboas.gitlab.io/courses/650-2013c/notes.pdf#page=25), Texas A&M Math 650, draft of December 3, 2013, §2.7, Theorems 6–8 and Lemma 3, pp. 23–26. The proof treats two variables; see the paragraph after Theorem 6 and Exercise 12 for higher dimensions.
