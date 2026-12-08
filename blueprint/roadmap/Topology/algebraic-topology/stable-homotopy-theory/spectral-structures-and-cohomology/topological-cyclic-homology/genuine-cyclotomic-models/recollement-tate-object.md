# Tate objects in a stable recollement

A functor $U:\mathcal C\to\mathcal D$ of stable infinity-categories exhibits
a recollement in this sense if it has fully faithful adjoints $L\dashv U\dashv R$.
For each $d\in\mathcal D$, its Tate object is
$T(d)=\operatorname{cofib}(L(d)\to R(d))$ in $\ker U$.

## Construction

Under $L\dashv U$, the map $L(d)\to R(d)$ corresponds to the inverse of
the counit $U R(d)\to d$. The unit $d\to U L(d)$ and the counit are
equivalences by full faithfulness, so applying $U$ to the canonical map
also gives an equivalence.
The functor $U$ is exact, since it is both a left and a right adjoint between
stable categories, so it sends the cofiber to zero.

## Depends on

- [Adjunction of infinity-categories](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/infinity-adjunction.md)
- [Exact functors between stable infinity-categories](../../../../../../CategoryTheory/higher-categories/stable-infinity-categories/exact-functor-characterization.md)

## Sources

- Benjamin Antieau and Thomas Nikolaus, *Cartier modules and cyclotomic spectra*, J. Amer. Math. Soc. 34 (2021), 1–78, DOI 10.1090/jams/951 — [published article](https://doi.org/10.1090/jams/951), Definition 5.6 (p. 53) and Definition 5.9 (p. 55). See also Lemma 5.8 (p. 54).
