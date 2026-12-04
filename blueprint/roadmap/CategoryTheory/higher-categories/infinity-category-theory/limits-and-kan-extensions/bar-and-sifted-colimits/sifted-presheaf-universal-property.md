# Presheaves preserving coproducts are the free sifted completion

Let C be a small infinity-category with finite coproducts and let D admit the relevant small sifted colimits. Restriction along Yoneda induces an equivalence Fun_sift(P_Σ(C),D)≃Fun(C,D). Here Fun_sift consists of functors preserving sifted colimits; finite-coproduct preservation of a functor C→D is not assumed.

## Proof sketch

The representables generate P_Σ(C) under sifted colimits. Extend a functor by its sifted presentations; the representables are projective for these presentations, which gives both independence of the presentation and full faithfulness of restriction.

## Depends on

- [Sifted presheaf completion](sifted-presheaf-completion.md)
- [Colimit in an infinity-category](../infinity-colimit.md)

## Expansion

- Expand the projective-representable generation and the independence/naturality of sifted presentations in the precise HTT 5.5.8.15 route. This is the missing local proof package for the displayed universal equivalence.

## Sources

- Tom Bachmann and Marc Hoyois, Norms in motivic homotopy theory, Astérisque 425 (2021), DOI 10.24033/ast.1147 — [source edition](https://doi.org/10.24033/ast.1147), §2.1, p11, free-sifted-completion statement citing HTT Proposition 5.5.8.15.
