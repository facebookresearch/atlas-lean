# Circle unit and counit in the chosen stable localization

In the Hovey–Shipley–Smith stable model of simplicial symmetric spectra,
smashing with $F_0 S^1$ and taking its internal function spectrum form a
Quillen equivalence. In its localization the derived unit
$X\to\Omega\Sigma X$ and counit $\Sigma\Omega X\to X$
are equivalences for every $X$. Here $\Sigma$ and $\Omega$ are the
intrinsic suspension and loop functors of this localization.

## Proof sketch

The stable pushout-product axiom makes the circle smash $L_0$ and
function spectrum $R_0$ a Quillen pair. HSS Theorem 3.1.14(3) gives the
adjoint weak-equivalence criterion for cofibrant source and stably
fibrant target, which in particular is level Kan. Equivalently the
free-spectrum inverse makes the derived left adjoint invertible.

Write $Q_c$ and $R_f$ for cofibrant and fibrant replacement. On a
cofibrant $A$ and a fibrant $B$, the actual derived unit and counit
are represented by

$$
A\longrightarrow R_0L_0A\longrightarrow R_0R_fL_0A,
\qquad
L_0Q_c R_0B\longrightarrow L_0R_0B\longrightarrow B.
$$

The first map of the unit composite and the last map of the counit
composite are those of the point-set adjunction. They are transported
as derived composites by Cisinski Theorem 7.5.30. The intrinsic-circle
comparison identifies these maps with the intrinsic unit and counit
by the two mate identities, not by comparing inverse objects alone.
The derived adjunction is an equivalence, so both transported maps
are equivalences.

## Depends on

- [The circle models intrinsic suspension and loops](circle-models-intrinsic-suspension-and-loops.md)
- [The stable model structure on symmetric sphere spectra](../../stable-structure/homotopy-groups-and-t-structures/symmetric-sphere-stable-model-structure.md)

## Proof depends on

- [Circle smash has a free-spectrum inverse](circle-smash-has-a-derived-free-spectrum-inverse.md)
- [The smash–function-spectrum adjunction](../smash-function-adjunction.md)

## Expansion

Identify the two derived adjunction maps, not just the inverse objects.

## Sources

- Hovey, Shipley and Smith, Symmetric spectra, Journal of the American Mathematical Society 13 (2000), 149–208 — [published source](https://doi.org/10.1090/S0894-0347-99-00320-3), Theorem 3.1.14(3) pp. 171–172 and Corollaries 5.3.8–9 p. 201.
- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, AMS (1999) — [published source](https://doi.org/10.1090/surv/063), Proposition 1.3.13 p. 19, for the replacement composites.
- Denis-Charles Cisinski, Higher Categories and Homotopical Algebra, Cambridge University Press (2019), corrected author edition 30 July 2026 — [source edition](https://cisinski.app.uni-regensburg.de/CatLR.pdf), Theorem 7.5.30 and its proof pp. 385–386, and Proposition 7.10.13 for the mapping-space comparison.
