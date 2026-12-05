# Circle unit and counit in the chosen stable localization

In the Hovey–Shipley–Smith stable model of simplicial symmetric spectra,
smashing with $F_0 S^1$ and taking its internal function spectrum form a
Quillen equivalence. In its localization the derived unit
$X\to\Omega\Sigma X$ and counit $\Sigma\Omega X\to X$
are equivalences for every $X$. Here $\Sigma$ and $\Omega$ are the
intrinsic suspension and loop functors of this localization.

## Proof sketch

The stable pushout-product axiom makes the point-set circle smash and
function object a Quillen pair. For cofibrant source and fibrant
target, HSS Theorem 3.1.14(3) gives the adjoint weak-equivalence
criterion; the target is level Kan because it is stable fibrant.
On localization, the full derived smash–function adjunction is the
intrinsic circle adjunction. Its left adjoint is invertible by the
free-spectrum inverse, so the right adjoint is its adjoint inverse.
In particular these are equivalences of the actual unit and counit,
not point-set stabilization assertions about unfibrant spectra.

## Depends on

- [The circle models intrinsic suspension and loops](circle-models-intrinsic-suspension-and-loops.md)
- [The stable model structure on symmetric sphere spectra](../../stable-structure/homotopy-groups-and-t-structures/symmetric-sphere-stable-model-structure.md)

## Proof depends on

- [Circle smash has a free-spectrum inverse](circle-smash-has-a-derived-free-spectrum-inverse.md)
- [The smash–function-spectrum adjunction](../smash-function-adjunction.md)

## Expansion

Identify the two derived adjunction maps, not just the inverse objects.

## Sources

- Hovey, Shipley and Smith, Symmetric spectra, Journal of the American Mathematical Society 13 (2000),149–208 — [published source](https://doi.org/10.1090/S0894-0347-99-00320-3), Theorem 3.1.14(3), including its level-Kan hypothesis, and Corollaries 5.3.8–9.
- Denis-Charles Cisinski, Higher Categories and Homotopical Algebra, Cambridge University Press (2019), corrected author edition 30 July 2026 — [published source](https://cisinski.app.uni-regensburg.de/CatLR.pdf), Full localization adjunction/mapping comparison, §§7.5/7.10.
