# The relative additive motive unit has K-theory coefficients

End_(Mot_R)(U_R Perf(R)) is canonically K(R) as a ring spectrum.

## Proof sketch

The relative unit is compact because its mapping space is the object-groupoid functor after forgetting the scalar action, which preserves filtered colimits. The relative S-construction identifies the presheaf of K of exact scalar-linear functors with the universal additive motive. Spectral Yoneda at the compact unit evaluates that presheaf as K of its self-functor category, which is Perf(R) by its free coefficient property. Composition matches tensor multiplication.

## Depends on

- [R-linear additive motives with filtered-colimit invariance](relative-filtered-additive-motives.md)
- [Algebraic K-theory of an associative ring spectrum](../stable-categorical-k-theory/categorical-k-invariants/k-theory-of-ring-spectra.md)

## Proof depends on

- [The Waldhausen K-theory spectrum](../exact-categories-and-s-constructions/waldhausen-k-theory-spectrum.md)
- [Connective K-theory is split-exact additive](../exact-categories-and-s-constructions/connective-split-exact-additivity.md)

## Sources

- D. Clausen, A. Mathew, N. Naumann and J. Noel, Descent and vanishing in chromatic algebraic K-theory via group actions, Annales scientifiques de l'École Normale Supérieure (2024) — [source edition](https://doi.org/10.24033/asens.2588), Construction2.14, p11, explicitly recovers K(A) as mapping from the relative unit; specialize to A=Perf(R).
- M.Hoyois, S.Scherotzke and N.Sibilla, Higher traces, noncommutative motives, and the categorified Chern character, Advances in Mathematics309 (2017),97--154 — [source edition](https://doi.org/10.1016/j.aim.2017.01.008), Proposition4.19 unit compactness; Lemmas5.20--5.22 andTheorem5.24 with their full relative S-construction/Yoneda proof, final author pp21,29--30.
