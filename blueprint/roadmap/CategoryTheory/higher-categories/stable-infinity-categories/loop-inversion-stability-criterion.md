# Loop inversion implies stability

A pointed ∞-category A with finite limits and invertible loop functor is stable.

## Proof sketch

Choose the inverse S of Ω and form spectral Yoneda levels Map_A(x,S^na). The terminal
presheaf is y(0), and maps from it to each representable are contractible, so pointing
does not change representable mapping spaces. Ordinary Yoneda and Ω-inversion then prove
this embedding fully faithful. Its image in spectral presheaves is closed under finite
limits and both shifts. In a stable presheaf category, cofibers are suspensions of
fibers and finite products are finite coproducts, so the image is closed under finite
colimits and satisfies the published stable square criterion.

## Depends on

## Sources

- Emily Riehl and Dominic Verity, Elements of Infinity-Category Theory, Cambridge, 2022 — [checked edition](https://emilyriehl.github.io/files/elements.pdf), Theorem 4.4.12(v), pp125–126 and following proof.
- Blumberg–Gepner–Tabuada, A universal characterization of higher algebraic K-theory, Geom. Topol. 17 (2013), 733–838 — [checked edition](https://doi.org/10.2140/gt.2013.17.733), Definition 2.15 and Proposition 4.8, spectral Yoneda construction.
- Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry, Vol. I, AMS, 2017, Chapter I.1: Some higher algebra — [checked edition](https://people.mpim-bonn.mpg.de/gaitsgde/Book/HA.pdf), §5.1.1–2, stable criterion and fiber/cofiber shifts.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), §5.1.3, Yoneda and pointwise functor limits.
