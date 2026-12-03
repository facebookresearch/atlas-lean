# Equality in quantum relative-entropy data processing

Let ρ,σ be finite-dimensional complex density matrices with supp ρ⊆supp σ, and let Φ be CPTP.
Then D(ρ||σ)=D(Φρ||Φσ) iff R_{σ,Φ}(Φρ)=ρ. Equivalently, a CPTP map simultaneously recovers ρ
and σ from their Φ-images. The support inclusion makes the relative entropies finite.

## Proof sketch

The sufficiency follows by applying data processing twice. Petz’s equality
characterization supplies the necessity and the explicit support-restricted map; use
its CPTP extension only outside the relevant support.

## Depends on

- [Support inclusion and Umegaki relative entropy](../quantum-relative-entropy/umegaki-relative-entropy.md)
- [The Petz recovery map](petz-recovery-map.md)

## Proof depends on

- [Support and trace preservation of the Petz map](petz-map-support-and-trace.md)
- [Data processing for quantum relative entropy under Kraus channels](../quantum-relative-entropy/relative-entropy-kraus-data-processing.md)

## Sources

- Patrick Hayden, Richard Jozsa, Dénes Petz and Andreas Winter, Structure of states which satisfy strong subadditivity of quantum entropy with equality, Communications in Mathematical Physics 246 (2004), 359–374 — [checked edition](https://arxiv.org/abs/quant-ph/0304007), Theorem 3 and equation 8, pp.3–4.
