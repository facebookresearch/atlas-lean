# The native HR model and the Eilenberg–MacLane coefficient spectrum

For every commutative ring R:Type, the native symmetric spectrum MathlibExt.SpectraSource.SymmetricSpectrum.eilenbergMacLane R represents the usual Eilenberg–MacLane coefficient spectrum HR in the category of spectra. The comparison is natural in R and identifies its reduced-free simplicial sphere levels, coordinate permutations and suspension structure maps with the standard HR model. No noetherian or nontriviality hypothesis is imposed.

## Proof sketch

Compare the reduced-free simplicial modules with the free modules on the non-basepoint sphere simplices and verify the suspension coordinates and permutation actions. Compare the resulting symmetric spectra under stable localization, including naturality in the coefficient ring.

## Depends on

- [MathlibExt.SpectraSource.SymmetricSpectrum.eilenbergMacLane](eilenberg-maclane-symmetric-spectrum.md)
- [MathlibExt.SpectraSource.SymmetricSequence.eilenbergMacLane](eilenberg-maclane-symmetric-sequence.md)

## Proof depends on

- [MathlibExt.SpectraSource.SymmetricSpectrum.eilenbergMacLane_dayStructureMap_app_smashMk](../../../../../not-yet-classified/eilenberg-mac-lane/eilenberg-mac-lane-day-structure-map-app.md)
- [MathlibExt.SpectraSource.SymmetricSpectrum.eilenbergMacLane_dayStructureMap](../../../../../not-yet-classified/eilenberg-mac-lane/eilenberg-mac-lane-day-structure-map.md)

## Expansion

Identify the simplicial carriers, permutations, and structure maps and show that the resulting comparison induces the stated natural equivalence after stable localization. Compare the coherent coefficient and module actions separately.

## Sources

- Hovey–Shipley–Smith, [Symmetric spectra](https://doi.org/10.1090/S0894-0347-99-00320-3), JAMS13(2000)149–208, Example 1.2.5 and §§2.2–3.
