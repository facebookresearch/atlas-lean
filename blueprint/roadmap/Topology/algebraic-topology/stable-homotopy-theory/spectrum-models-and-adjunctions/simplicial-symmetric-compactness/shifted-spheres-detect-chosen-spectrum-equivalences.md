# Shifted spheres detect chosen-spectrum equivalences

A map of spectra in the Hovey–Shipley–Smith stable localization is an
equivalence if and only if it induces isomorphisms on
$[\Sigma^k\mathbb S,-]$ for every $k\in\mathbb Z$. These are
homotopy-category maps in that localization, not naive level homotopy
groups of arbitrary symmetric spectra.

## Proof sketch

The represented exact sequence of a cofiber reduces detection to a
zero-object test. If all shifted sphere groups of $Z$ vanish, replace
$Z$ by a stable fibrant spectrum $RZ$. For every $n,r\ge 0$,
simplicial enrichment and the free/evaluation adjunction compute
$[F_n S^r,Z]=\pi_0\operatorname{Map}_*(S^r,(RZ)_n)$, which is
$\pi_r((RZ)_n)$ at the given basepoint (the component set for $r=0$). The free spheres
are shifted units, so these tests make each Kan level weakly
contractible. The map $RZ\to 0$ is then a level equivalence and
hence a stable equivalence. The calculation needs stable
fibrant replacement, whether or not the original spectrum is semistable.

## Depends on

- [The category of spectra](../../spectra.md)
- [Sphere spectrum](../../../../not-yet-classified/stable-spectra-infinity-source/sphere-spectrum.md)
- [The circle models intrinsic suspension and loops](circle-models-intrinsic-suspension-and-loops.md)

## Proof depends on

- [Free simplicial spheres are sphere shifts](free-simplicial-spheres-are-derived-sphere-shifts.md)
- [The chosen symmetric-spectrum localization is stable](chosen-symmetric-spectrum-localization-is-stable.md)
- [The stable model structure on symmetric sphere spectra](../../stable-structure/homotopy-groups-and-t-structures/symmetric-sphere-stable-model-structure.md)
- [Free evaluation adjunction](../../../../not-yet-classified/free/free-evaluation-adjunction-2.md)
- [The homotopy category of a stable infinity-category is triangulated](../../../../../CategoryTheory/higher-categories/stable-infinity-categories/stable-category-homotopy-category-triangulated.md)

## Expansion

Relate represented groups to the tests on each stable fibrant level.

## Sources

- Hovey, Shipley and Smith, *Symmetric spectra*, JAMS 13 (2000), 149–208 — [published source](https://doi.org/10.1090/S0894-0347-99-00320-3), Proposition 2.2.6(3), Corollary 3.1.8 and Corollary 3.4.13.
- Denis-Charles Cisinski, *Higher Categories and Homotopical Algebra*, Cambridge University Press (2019), corrected author edition of 30 July 2026 — [published source](https://cisinski.app.uni-regensburg.de/CatLR.pdf), Proposition 7.10.13 for the derived mapping calculation.
- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, AMS (1999) — [published source](https://doi.org/10.1090/surv/063), Lemma 7.1.10 and the all-integer represented exact sequences.
