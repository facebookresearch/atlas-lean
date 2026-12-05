# Colimit functors on local systems are classified by spectral coefficients

For every U-small infinity-groupoid S, the functor D↦F_D, where F_D(X)=colim_(t in S)(D(t) smash X(t)), is an equivalence of full infinity-categories Fun(S,Sp_U)≃Fun^L(Fun(S,Sp_U),Sp_U). It classifies all colimit-preserving functors and coherent natural transformations, with no finite or connected assumption on S. An inverse sends F to the local system s↦F(I_s), with transport obtained from coherent inversion of paths in the first variable of I_s(t).

## Proof sketch

Stabilize space-valued local systems pointwise, then apply the free presheaf cocompletion theorem to Fun(S,Spaces_U)=P_U(S^op). It yields Fun(S^op,Sp_U), identified with Fun(S,Sp_U) by coherent inversion in the groupoid. Unraveling the representable extension gives the derived diagonal tensor/colimit formula F_D(X)=p!(D smash X). Full Kan universality proves full faithfulness and retains transformations. The coefficient is recovered on I_s by co-Yoneda; the separate path-kernel evaluation supplies that formula. This is the entire classification used in NS I.4.1(iv), not a classification only on compact or finite-valued X.

## Depends on

- [Spectra parametrized by a space](../../../spectral-structures-and-cohomology/stable-duality-and-transfer/parametrized-spectra.md)
- [The smash product of spectra](../../../smash-product-of-spectra.md)
- [Pushforward of a parametrized spectrum](../../../spectral-structures-and-cohomology/stable-duality-and-transfer/parametrized-spectrum-pushforward.md)

## Proof depends on

- [Groupoid spectral presheaves and stabilization](groupoid-spectral-presheaf-stabilization.md)
- [Presheaves are the free small-colimit completion](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/presheaves-free-cocompletion.md)
- [Representables generate presheaves under small colimits](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/presheaves-generated-by-representables.md)
- [Pointwise left Kan extension](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/pointwise-left-kan-extension.md)
- [Path-kernel evaluation of spectral coefficients](path-kernel-coefficient-evaluation.md)

## Expansion

1. Pass from the full stabilization equivalence to the free presheaf
   cocompletion adjunction and identify its restriction on representables.
2. Use groupoid inversion to recover covariant spectral coefficients;
   compare the left Kan extension formula with the diagonal smash colimit.
3. Show that evaluation on induced spheres is inverse to this formula,
   with the same coherent natural transformations and transports.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [checked edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1(iv), full classification and unraveling, author p. 29.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Theorem 5.1.5.6 and Lemmas 5.1.5.2–5, pp. 321–324.
- Jacob Lurie, Higher Algebra, 18 September 2017 — [checked edition](https://www.math.ias.edu/~lurie/papers/HA.pdf), Corollary 1.4.4.5 and proof, p. 157.
