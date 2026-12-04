# Spectrification of a sequential prespectrum

Let C be pointed and presentable, and let X_n∈C with coherent maps ΣX_n→X_(n+1) be a sequential prespectrum. Its associated spectrum in Sp(C) is colim_(n≥0)Σ^(-n)σ_CX_n, with transition maps induced by the structure maps. This construction is left adjoint to the functor sending E∈Sp(C) to the prespectrum n↦Ω^∞Σ^nE.

## Proof sketch

Mapping the displayed colimit into E gives the coherent limit of Map_C(X_n,Ω^∞Σ^nE). Compatibility in this limit is precisely compatibility with the prespectrum structure maps. This gives the required mapping-space adjunction and identifies the associated spectrum, without assuming that the original structure maps are loop equivalences. Here σ_C is the canonical suspension spectrum functor from universal stabilization, paired with the zero evaluation right adjoint through the Pr^L–Pr^R tower description.

## Depends on

- [Presentability and stability of spectrum objects](spectrum-objects-presentable-stable.md)
- [The universal stabilization of a presentable category](universal-stabilization.md)
- [Loops and suspension in a stable ∞-category](stable-loop-suspension-equivalence.md)
- [Colimit in an infinity-category](../infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)

## Sources

- Andrew Blumberg, David Gepner and Gonçalo Tabuada, A universal characterization of higher algebraic K-theory, Geometry & Topology 17 (2013), 733–838, DOI 10.2140/gt.2013.17.733 — [source edition](https://msp.org/gt/2013/17-2/gt-v17-n2-p03-s.pdf), BGT §2.3, p750, the suspension spectrum adjunction; §7.1, pp789–791, the associated S spectrum. The displayed colimit follows by the mapping-space adjunction and preserves the original structure maps.
