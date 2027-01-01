# Enriched monoidal functors and Day convolution

Let V be a cosmos: a locally small, complete and cocomplete closed symmetric monoidal category, with the required limits and colimits taken in the chosen universes. Let C be a small symmetric monoidal V-category. Day convolution gives the V-functor category [C,V] a closed symmetric monoidal structure. Keep the multiplication of the index category and the tensor product of V distinct in the formulas.

## Depends on

- [Enriched Yoneda, weighted limits and Kan extension](enriched-yoneda-kan.md)
- [Lax, strong and oplax monoidal structures on an enriched functor](enriched-monoidal-functors.md) — the unit and tensor constraints, enriched naturality and coherence laws.

## Expansion

1. The enriched coend formula for Day convolution and its identification with the left Kan extension, including the Kan extension unit, the Yoneda unit, and the associativity and symmetry comparisons.
2. For each $V$-functor $G:C\to V$, the internal-Hom end formulas for the right adjoints to $-\star G$ and $G\star -$, with both adjunctions, naturality in all variables and the coherence equations.

## Source-specific criteria

### Small symmetric monoidal enriched index

Write m: C⊗_V C→C for the enriched tensor functor, and let e be its unit. For V-functors F and G, the convolution and unit are

\[
(F\star G)(c)=\int^{a,b\in C} C(m(a,b),c)\otimes F(a)\otimes G(b),
\qquad J(c)=C(e,c).
\]

The Hom factor C(m(a,b),c) is an object of V. For an ordinary small index category, the corresponding formula uses a copower by the ordinary Hom set. Smallness of C and the cosmos hypotheses provide the ends and coends; closedness of V makes tensoring preserve the relevant colimits. No model-category cofibrancy hypothesis is part of this categorical statement.

Loregian, Proposition 6.2.1, proves the monoidal structure, with unit and associativity obtained from enriched Yoneda and Fubini. The symmetry comes from the symmetric monoidal structure of C and V. Proposition 6.2.3 identifies convolution with the enriched left Kan extension Lan_m(F⊠G), where F⊠G is the external tensor product on C⊗_V C. For ordinary categories this is the usual diagram on C×C. Preserve the unit natural transformation of this Kan extension in the comparison.

Remark 6.2.4 gives the internal-Hom end formula. With the right adjoint to −⋆G written on the right, it is

\[
[G,H]_{\star}(c)=\int_{b\in C}[G(b),H(m(c,b))]_V.
\]

The right adjoint to G⋆− has the corresponding formula with m(b,c). In the symmetric case these descriptions are related by the given symmetry, which also gives Loregian's displayed order of the two index factors; for a merely monoidal index their left and right variances must be stated separately. Pointwise tensor, when it exists with the stated index and enrichment hypotheses, is a separate construction from Day convolution.

### Promonoidal variant

For a small promonoidal V-category, specify the multiplication profunctor P: Cᵒᵖ⊗_V Cᵒᵖ⊗_V C→V, unit profunctor J: C→V, and their associativity and unit isomorphisms. Loregian, Proposition 5.5.3 and Remark 5.5.4, construct the convolution by the same coend formula with C(m(a,b),c) replaced by P(a,b;c), using the tensor product of the cosmos V. A symmetric promonoidal structure supplies symmetry. The symmetric monoidal V-category statement above is the representable case covered by Propositions 6.2.1 and 6.2.3; its displayed closedness formula uses that representability.

## References

- Fosco Loregian, [*(Co)end Calculus*](https://doi.org/10.1017/9781108778657), Cambridge University Press, 2021, Proposition 5.5.3, Remark 5.5.4, Propositions 6.2.1 and 6.2.3 and Remark 6.2.4.
- Brian Day, *On closed categories of functors*, *Reports of the Midwest Category Seminar IV*, Lecture Notes in Mathematics **137**, Springer, 1970, pp. 1–38.
- G. M. Kelly, *Basic Concepts of Enriched Category Theory*, London Mathematical Society Lecture Note Series **64**, Cambridge University Press, 1982, for the enriched-category foundations.
