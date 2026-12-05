# Presheaves preserving coproducts are the free sifted completion

Let C be a small infinity-category with finite coproducts and let D admit the relevant small sifted colimits. Restriction along Yoneda induces an equivalence Fun_sift(P_Σ(C),D)≃Fun(C,D). Here Fun_sift consists of functors preserving sifted colimits; finite-coproduct preservation of a functor C→D is not assumed.

## Proof sketch

Each F∈P_Σ(C) is the colimit of its representable element diagram, and C/F is sifted. For g:C→D, embed D fully faithfully by opposite Yoneda into an auxiliary category E admitting the relevant small colimits and preserving and reflecting those already existing in D. Free presheaf cocompletion extends g to a colimit-preserving P(C)→E. Its value at F is the sifted colimit of the element diagram, so it lands in D; restriction to P_Σ(C) preserves sifted colimits because the inclusion computes them pointwise. The pointwise Kan-extension formula gives this extension coherently as Lan_y g. For any sifted-colimit-preserving h, the same element cocones make Lan_y(hy)→h an equivalence. Full faithfulness of Yoneda makes g→(Lan_y g)y an equivalence. These are the unit and counit in the full functor infinity-categories, proving the displayed equivalence and its naturality. All element indices are small in the original colimit universe; only an auxiliary enclosing universe is used for E.

## Depends on

- [Sifted presheaf completion](sifted-presheaf-completion.md)
- [Colimit in an infinity-category](../infinity-colimit.md)
- [The higher Yoneda embedding](../../yoneda-and-presheaves/infinity-yoneda-embedding.md)

## Proof depends on

- [The category of elements presents a presheaf](presheaf-elements-density.md)
- [Elements of a product-preserving presheaf admit finite coproducts](product-presheaf-elements-have-coproducts.md)
- [Sifted colimits in PΣ are pointwise](sifted-presheaf-colimits-are-pointwise.md)
- [Pointwise left Kan extension](../../../../adjunctions-and-kan-extensions/infinity-kan-extensions/pointwise-left-kan-extension.md)
- [Presheaves are the free small-colimit completion](../../../../adjunctions-and-kan-extensions/infinity-kan-extensions/presheaves-free-cocompletion.md)
- [A colimit-preserving opposite Yoneda embedding](../../../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/presheaves-and-ind-completions/opposite-presheaf-colimit-embedding.md)
- [The higher Yoneda embedding is fully faithful](../../yoneda-and-presheaves/infinity-yoneda-fully-faithful.md)

## Sources

- Tom Bachmann and Marc Hoyois, Norms in motivic homotopy theory, Astérisque 425 (2021), DOI 10.24033/ast.1147; locators in the [author copy dated 28 May 2020](https://hoyois.app.uni-regensburg.de/papers/norms.pdf), §2.1, p. 11, free-sifted-completion statement citing HTT Proposition 5.5.8.15.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Lemmas 5.1.5.3 and5.3.5.7, Theorem 5.1.5.6, Proposition 5.5.8.10(4) and Proposition 5.5.8.15(1)–(2); explicit category-of-elements/Kan-extension proof of the full sifted restriction equivalence.
