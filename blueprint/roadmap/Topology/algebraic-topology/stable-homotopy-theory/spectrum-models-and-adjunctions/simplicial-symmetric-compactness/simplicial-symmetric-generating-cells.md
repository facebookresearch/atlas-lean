# Generating cells in the simplicial symmetric stable model

The generating stable cofibrations are F_n(∂Δ[r]_+→Δ[r]_+) for n,r≥0. An I-cell spectrum is built from zero by an ordinal-indexed succession of pushouts of coproducts of these maps, with colimits at limit stages. A finite subcomplex uses finitely many cells and contains the attaching domains of all its chosen cells.

## Proof sketch

By the free/evaluation adjunction, the free boundary family detects
level trivial fibrations. These are the stable trivial fibrations, so
the stable cofibrations are its left lifting class. The free boundary
maps are level monomorphisms by the free-spectrum formula. Pushouts
and transfinite compositions of these maps are level monomorphisms:
colimits of spectra are levelwise, and simplicial sets compute their
colimits degreewise. Thus a finite subcomplex can be specified by
finitely many chosen cell labels whose original attaching maps land
in the previously chosen cells. Its inclusion is a literal subobject.

## Depends on

- [The category of spectra](../../spectra.md)
- [The stable model structure on symmetric sphere spectra](../../stable-structure/homotopy-groups-and-t-structures/symmetric-sphere-stable-model-structure.md)
- [Free evaluation adjunction](../../../../not-yet-classified/free/free-evaluation-adjunction-2.md)

## Proof depends on

- [Stable trivial fibrations of symmetric spectra are level trivial](symmetric-stable-trivial-fibrations-are-level-trivial.md)

## Expansion

Define the labelled cellular construction and its inclusions.

## Sources

- Hovey, Shipley and Smith, Symmetric spectra, Journal of the American Mathematical Society 13 (2000),149–208 — [published source](https://doi.org/10.1090/S0894-0347-99-00320-3), Proposition 1.2.10, Proposition 2.2.7, Proposition 3.4.2 and Lemma 3.4.5.
