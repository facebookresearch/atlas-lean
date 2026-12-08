# Stable exactness of derived smash and function spectra

In the ordinary stable homotopy category of the selected symmetric-spectrum model, derived smash with a fixed spectrum preserves cofiber triangles. The derived function spectrum F(−,Y) sends a cofiber triangle A→B→C to a fiber sequence F(C,Y)→F(B,Y)→F(A,Y). F(X,−) is exact in its second variable. All replacements are cofibrant in tensor sources and fibrant in function targets.

## Proof sketch

In the chosen stable localization, derived smash with a fixed
spectrum is a left adjoint and preserves cofibers. The right
adjoint $F(X,-)$ preserves fibers. Both preserve the zero object,
so stability supplies their exactness. To treat the first variable
of $F$, test with maps from any $T$. By the derived adjunction the
resulting comparison is the mapping-space limit for maps into $Y$
from the cofiber sequence obtained by smashing with $T$. This gives
the actual reversed fiber sequence in the chosen localization. The
distinguished triangles in its homotopy category are the triangles
of these cofiber sequences. Their identification with the ordinary
model homotopy category follows by applying the localization
universal property to nerves of ordinary categories.

## Depends on

- [The smash product of spectra](../../smash-product-of-spectra.md)
- [The derived function spectrum](../function-spectrum.md)
- [The smash–function-spectrum adjunction](../../spectrum-models-and-adjunctions/smash-function-adjunction.md)
- [The category of spectra](../../spectra.md)

## Proof depends on

- [The chosen symmetric-spectrum localization is stable](../../spectrum-models-and-adjunctions/simplicial-symmetric-compactness/chosen-symmetric-spectrum-localization-is-stable.md)
- [The homotopy category of a stable infinity-category is triangulated](../../../../../CategoryTheory/higher-categories/stable-infinity-categories/stable-category-homotopy-category-triangulated.md)

## Expansion

Construct the natural cofiber and fiber comparisons in the chosen model.

## Sources

- Hovey, Shipley and Smith, Symmetric spectra, Journal of the American Mathematical Society 13 (2000),149–208 — [published source](https://doi.org/10.1090/S0894-0347-99-00320-3), Theorem 2.2.10 and Corollaries 5.3.8–9.
- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, AMS (1999) — [published source](https://doi.org/10.1090/surv/063), Proposition 4.3.1, Proposition 6.4.1, Theorem 7.1.11; exact derived adjoints.
- Lewis, May, Steinberger and McClure, Equivariant Stable Homotopy Theory, Lecture Notes in Mathematics 1213, Springer (1986) — [published source](https://doi.org/10.1007/BFb0075778), ChapterIII Lemma 2.5, formal function/cofiber comparison.
