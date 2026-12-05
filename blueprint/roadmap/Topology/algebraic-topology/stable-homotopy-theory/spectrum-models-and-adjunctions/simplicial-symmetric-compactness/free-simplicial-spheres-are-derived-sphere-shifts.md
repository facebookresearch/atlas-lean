# Free simplicial spheres are sphere shifts

Let $S^r$ be the pointed simplicial sphere $Δ[r]_+/∂Δ[r]_+$, with
$S^0=Δ[0]_+$. For $n,r\ge 0$, the free spectrum $F_n S^r$ represents
$\Sigma^{r-n}\mathbb S$ in the Hovey–Shipley–Smith stable localization,
where $\mathbb S=F_0S^0$ is the unit and the integer shifts use the
derived circle adjunction.

## Proof sketch

The free product formula expresses $F_n S^r$ as the product of $n$
copies of $F_1 S^0$ with $F_0 S^r$, and the factors are cofibrant.
The realization of $Δ[r]_+/∂Δ[r]_+$ is a based $r$-sphere,
so it and the $r$-fold smash of the simplicial circle represent the
same pointed space. This is an equivalence in the pointed
Kan–Quillen localization, not an isomorphism of the two simplicial
models. The free level-zero functor is left Quillen and monoidal;
hence $F_0 S^r$ is the $r$-fold derived circle power. Cancel the
inverse powers using the product equivalence induced by
$\lambda$. The convention in degree zero gives the unit, and the
negative powers are the derived inverse, not naive stable groups.

## Depends on

- [The category of spectra](../../spectra.md)
- [Sphere spectrum](../../../../not-yet-classified/stable-spectra-infinity-source/sphere-spectrum.md)
- [Free evaluation adjunction](../../../../not-yet-classified/free/free-evaluation-adjunction-2.md)
- [The circle models intrinsic suspension and loops](circle-models-intrinsic-suspension-and-loops.md)

## Proof depends on

- [Circle smash has a free-spectrum inverse](circle-smash-has-a-derived-free-spectrum-inverse.md)
- [Suspension spectra](../../suspension-spectra.md)
- [The stable model structure on symmetric sphere spectra](../../stable-structure/homotopy-groups-and-t-structures/symmetric-sphere-stable-model-structure.md)

## Expansion

Compare the two sphere models and iterate the free product equivalences.

## Sources

- Hovey, Shipley and Smith, Symmetric spectra, Journal of the American Mathematical Society 13 (2000),149–208 — [published source](https://doi.org/10.1090/S0894-0347-99-00320-3), Proposition 2.2.6(1), Example 3.1.10 and Corollary 5.3.8.
- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, AMS (1999) — [published source](https://doi.org/10.1090/surv/063), Theorem 3.6.7 and Proposition 4.2.17 for the pointed monoidal realization comparison.
