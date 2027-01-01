# Differentials and pullbacks of surjective homomorphisms

Let $\alpha:B\to B'$ be a surjective homomorphism of complex abelian varieties. The
differential at the origin and the pullback of global holomorphic $1$-forms satisfy

$$
d\alpha:Y_B\twoheadrightarrow Y_{B'},\qquad
\delta\alpha:D_{B'}\hookrightarrow D_B.
$$

That is, $d\alpha$ is surjective and $\delta\alpha$ is injective. No connectedness of
$\ker\alpha$ is required.

## Depends on

- [Holomorphic $1$-forms, tangent spaces, differential and pullback](forms-and-differentials-at-the-origin.md)

## Proof depends on

- [Lifting points along a surjective morphism locally of finite type](../../schemes-and-morphisms/schemes-affine-schemes-and-stalks/points-and-sections-of-schemes/exists-comp-eq-of-surjective-of-locally.md), over $\mathbb C$
- [Naturality of the exponential](naturality-of-the-exponential.md)
- [The exponential and the lattice of periods](../../abelian-varieties/gaudron-r-mond-isogeny-estimate/autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md), for surjectivity of the exponential and countability of its kernel in positive dimension
- [Cardinality of the real line](../../../SetTheory/cardinal-arithmetic/cardinalities-of-real-intervals/real-line.md), for uncountability of a nonzero complex vector space such as a nonzero quotient of $Y_{B'}$
- [Perfectness of the evaluation pairing](invariant-forms-and-evaluation.md)
- [Adjointness of pullback and differential](pullback-and-composition.md)

## Remarks

For a surjective $\alpha$ the surjectivity of $d\alpha$ also follows from the smoothness of $\ker\alpha$, as in
[The differential and the kernel of a surjective homomorphism of complex abelian varieties](one-forms-and-hecke-operators-steps/surjective-homomorphisms-are-surjective-on-tangent-spaces.md);
the adjointness and the perfectness of the pairings then give the injectivity of $\delta\alpha$.

## Sources

- A. Huber and G. Wüstholz, *Transcendence and Linear Relations of 1-Periods*, Cambridge Tracts
  in Mathematics 227, Cambridge University Press, 2022, §8.1.1, proof of Lemma 8.4 (exactness of
  the Lie functor), and Appendix C.2, proof of Lemma C.4 (exactness of the dual Lie functor on
  semi-abelian varieties). See also §2.1, Example 2.4, for the category up to isogeny, and §5.2,
  diagrams (5) and (6), for the exponential sequences.
- Mathlib, `Mathlib/LinearAlgebra/Dual/Defs.lean`, `LinearMap.dualMap_injective_of_surjective`.
