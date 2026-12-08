# Free simplicial spheres are sphere shifts

Let $S^r$ be the pointed simplicial sphere $\Delta[r]_+/\partial\Delta[r]_+$, with
$S^0=\Delta[0]_+$. For $n,r\ge0$, the free spectrum $F_nS^r$ represents
$\Sigma^{r-n}\mathbb S$ in the Hovey–Shipley–Smith stable localization,
where $\mathbb S=F_0S^0$ is the unit. Here $\Sigma$ is the intrinsic
suspension, and negative powers mean powers of its inverse.

## Proof sketch

The realization in Mandell–May–Schwede–Shipley, Theorem 19.3,
is a Quillen equivalence from simplicial to topological symmetric
spectra. Its right adjoint, levelwise singular complex, commutes with
level evaluation. Thus realization carries the free left adjoint
$F_n$ to the topological free left adjoint: $|F_nK|\cong F_n^{\mathrm{top}}|K|$.
It carries $F_0S^0$ to the topological sphere unit. The realization of
the simplex with its boundary collapsed is a based topological
$r$-sphere (in degree zero, a two-point based space).

Schwede's comparison with EKMM $S$-modules computes
$\Lambda(F_n^{\mathrm{top}}K)\cong S_c^{-n}\wedge K$ and identifies
the image of the topological symmetric sphere with the EKMM unit.
The comparison is left Quillen for the positive stable symmetric
model, which has the same weak equivalences as the ordinary stable
model. For $n>0$, the free spectrum on the based CW sphere in level
$n$ is positive cofibrant, so this formula computes its left-derived
value. For the unit, Schwede's Proposition 2.1 gives the actual stable
equivalence from the symmetric sphere to the image of the EKMM unit
under the right adjoint; that right adjoint preserves weak
equivalences on all $S$-modules. No positive cofibrancy of the symmetric
sphere is assumed.

In this comparison $S_c^{-n}$ is the cofibrant $n$-fold desuspension
of the EKMM unit. Schwede's proof of Theorem 3.1, part (f), identifies
the image of $F_n^{\mathrm{top}}S^n\to\mathbb S_{\mathrm{top}}$ with the
$n$-fold desuspension equivalence. The based tensor $S_c^{-n}\wedge S^r$
represents the $r$-fold suspension of that desuspension. The derived
equivalences preserve the zero object and the suspension pushout, so the
corresponding object in the HSS localization is $\Sigma^{r-n}\mathbb S$.
In the HSS model, derived smash carries the suspension pushout of the
unit to the suspension pushout of the smashed object. The unit's
suspension is $F_0S^1$, and HSS Example 3.1.10 identifies its smash
inverse as $F_1S^0$. The same pushout argument covers $n=0$ directly:
the derived $F_0$ sends the successive pointed suspension pushouts of
$S^0$ to those of $\mathbb S$. All these identifications concern objects
in the localization.

## Depends on

- [The category of spectra](../../spectra.md)
- [Sphere spectrum](../../../../not-yet-classified/stable-spectra-infinity-source/sphere-spectrum.md)
- [Free evaluation adjunction](../../../../not-yet-classified/free/free-evaluation-adjunction-2.md)
- [Suspension and loops in a pointed infinity-category](../../../../../CategoryTheory/higher-categories/stable-infinity-categories/pointed-suspension-loop-adjunction.md)

## Proof depends on

- [Circle smash has a free-spectrum inverse](circle-smash-has-a-derived-free-spectrum-inverse.md)
- [Suspension spectra](../../suspension-spectra.md)
- [The stable model structure on symmetric sphere spectra](../../stable-structure/homotopy-groups-and-t-structures/symmetric-sphere-stable-model-structure.md)

## Expansion

Compare the two sphere models and iterate the free product equivalences.

## Sources

- M. Hovey, B. Shipley and J. Smith, [*Symmetric spectra*](https://doi.org/10.1090/S0894-0347-99-00320-3), *J. Amer. Math. Soc.* **13** (2000), 149–208, Definition 2.2.5, Proposition 2.2.7(3), Example 3.1.10, Proposition 3.4.2(3) and Corollary 5.3.8.
- M. A. Mandell, J. P. May, S. Schwede and B. Shipley, [*Model categories of diagram spectra*](https://doi.org/10.1112/S0024611501012692), *Proc. London Math. Soc.* **82** (2001), 441–512, Example 4.2 and §19, especially Theorem 19.3, for the free topological symmetric spectrum and the strong monoidal realization comparison.
- S. Schwede, [*S-modules and symmetric spectra*](https://doi.org/10.1007/s002080000165), *Math. Ann.* **319** (2001), 517–532, §2 (pp. 519 and 522) for the free-spectrum and unit formulas, Proposition 2.1 for the sphere equivalence, Theorem 3.1 proof part (f) for the desuspension map, and Theorem 5.1(i) and proof for the positive stable Quillen equivalence.
- M. Hovey, [*Model Categories*](https://doi.org/10.1090/surv/063), Mathematical Surveys and Monographs 63, AMS (1999), Theorem 3.6.7 and Proposition 4.2.17 for pointed realization; Definition 6.1.1 for the suspension cylinder quotient.
- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May, [*Rings, Modules, and Algebras in Stable Homotopy Theory*](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), Mathematical Surveys and Monographs 47, AMS (1997), VII §2 and Theorem VII.4.6 for the tensors and topological model structure on $S$-modules.
- A. Mazel-Gee, [*Quillen adjunctions induce adjunctions of quasicategories*](https://nyjm.albany.edu/j/2016/22-4v.pdf), *New York J. Math.* **22** (2016), 57–93, Theorem 2.1 and Appendix A.2 for the localized adjunction and equivalence.
- D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Cambridge University Press (2019), [corrected author edition, 30 July 2026](https://cisinski.app.uni-regensburg.de/CatLR.pdf), Theorem 7.9.8 and the dual of Remark 7.9.10 for the derived pushout comparison.
