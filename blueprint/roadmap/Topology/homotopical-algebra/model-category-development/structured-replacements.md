# Replacement preserving algebraic structure

Use the transferred algebra and module model categories to construct their own functorial replacements. The replacement maps are algebra or module morphisms. Compare their underlying spectra naturally with spectrum replacements and compare the derived forgetful functors. An arbitrary spectrum fibrant replacement need not preserve multiplication strictly.

## Depends on

- [Functorial factorization and replacement](functorial-replacements.md)
- [Transfer to operadic algebras and modules](algebra-module-transfer.md)

## Expansion

Retain the following mathematical requirements and their distinct source hypotheses.

- **9.1** Construct functorial replacement inside operadic algebra and module model categories.

- **9.2** replacement maps are algebra or module morphisms; the underlying spectra are related to spectrum replacements by natural weak-equivalence comparisons.

- **9.3** Provide compatibility with the forgetful derived functors.

- **9.4** Avoid requiring an arbitrary spectrum fibrant replacement to preserve multiplication strictly.

## Source-specific criteria

### Structured replacements and forgetful comparison

Let D be one of the specified full operadic algebra or module model categories. Its forgetful functor U:D->C creates weak equivalences and fibrations. Fix complete functorial factorizations in D and C with their actual arrow maps and factor equations.

Then the cofibrant and fibrant replacements Q_D and R_D and their natural weak equivalences are morphisms of the algebra/module structures. Their underlying objects compare naturally with the base replacements by weak-equivalence zigzags, including UQ_D(A)->U(A)<-Q_C U(A), and the analogous fibrant zigzags obtained by applying R_C. The localized forgetful functor agrees naturally with its derived right functor. Underlying cofibrancy is asserted only when a separate strong-admissibility theorem supplies it.

### Related source criteria

- See [algebra module transfer](algebra-module-transfer.md#source-specific-criteria).
- See [functorial replacements](functorial-replacements.md#source-specific-criteria).
- See [relative modules scalars](relative-modules-scalars.md#source-specific-criteria).

## References

- Schwede–Shipley, *Algebras and modules in monoidal model categories*, Lemma A.3, complete functorial small-object factors: https://arxiv.org/pdf/math/9801082
- Hovey, *Model Categories*, Chapter 1, functorial model replacements and derived functors: https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-model-cats.pdf
