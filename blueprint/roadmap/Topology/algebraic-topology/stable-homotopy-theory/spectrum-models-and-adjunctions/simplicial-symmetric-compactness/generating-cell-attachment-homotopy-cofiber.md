# The homotopy cofiber of a generating cell attachment

In the simplicial symmetric model, attach one cell to a generating-cell
spectrum $E$ by a pushout of $F_n∂Δ[r]_+\to F_nΔ[r]_+$. The
inclusion $E\to E'$ is a stable cofibration. Its derived cofiber is
$F_n(Δ[r]_+/∂Δ[r]_+)$, hence $\Sigma^{r-n}\mathbb S$ in the
stable localization. In particular, finitely many such generating cells
yield a finite sphere-cell spectrum in the derived sense.

## Proof sketch

The ordinary attachment is a pushout along the free boundary
cofibration, and its three inputs are cofibrant. For any stable
fibrant target, mapping out gives a pullback of Kan complexes in
which the leg induced by the boundary cofibration is a Kan fibration.
Thus it is a homotopy pullback and proves the attachment is a derived
pushout. The ordinary quotient by $E$ represents the derived cofiber
for the same reason applied to $E\to E'$. The free functor preserves
the quotient of the cell by its boundary (use the adjoined basepoint
also at $r=0$), yielding the stated sphere shift. In the stable
localization the cofiber sequence rotates to an attachment by a map
from $\Sigma^{r-n-1}\mathbb S$ into $E$; the attaching map is
the desuspended boundary with the cofiber-rotation convention.

## Depends on

- [Generating cells in the simplicial symmetric stable model](simplicial-symmetric-generating-cells.md)
- [Finite spectra](../../finite-spectra.md)

## Proof depends on

- [Free simplicial spheres are sphere shifts](free-simplicial-spheres-are-derived-sphere-shifts.md)
- [The chosen symmetric-spectrum localization is stable](chosen-symmetric-spectrum-localization-is-stable.md)
- [The stable model structure on symmetric sphere spectra](../../stable-structure/homotopy-groups-and-t-structures/symmetric-sphere-stable-model-structure.md)
- [The homotopy category of a stable infinity-category is triangulated](../../../../../CategoryTheory/higher-categories/stable-infinity-categories/stable-category-homotopy-category-triangulated.md)

## Expansion

Compare the attaching pushout, its cofiber and its signed rotation.

## Sources

- Hovey, Shipley and Smith, Symmetric spectra, Journal of the American Mathematical Society 13 (2000),149–208 — [published source](https://doi.org/10.1090/S0894-0347-99-00320-3), Propositions 2.2.7 and 3.4.2 and the simplicial model structure in §3.4.
- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, AMS (1999) — [published source](https://doi.org/10.1090/surv/063), Stable cofiber triangles and signed rotation, Proposition 7.1.6 and Definition 7.1.5.
