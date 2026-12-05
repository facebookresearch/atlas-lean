# Functorial augmented Reedy cofibrant resolutions

For a model category C with all small limits and colimits and specified functorial factorizations, there is a functor Γ:C→C^Δ with natural augmentation Γ(X)→const(X), weak in every degree, and every latching map L_nΓ(X)→Γ(X)_n a cofibration. The universal latching cocones and the maps Γ(f) preserve identity, composition and augmentation. Γ(X)_0 is cofibrant; no equality Γ(X)_0=X is asserted for arbitrary X.

## Proof sketch

Factor the initial cosimplicial diagram→const(X) as a Reedy cofibration followed by a Reedy trivial fibration. The relative latching maps are the absolute latching maps, including n=0. The Reedy weak-equivalence clause gives each augmentation component. Applying the functorial factorization to the constant-diagram functor supplies Γ(f) and all naturality laws. Choose the actual latching colimit cocones used by this construction.

## Depends on

- [The Reedy model structure with functorial factorization](reedy-model-structure.md)
- [The simplex Reedy structure and its native latching index](simplex-reedy-and-latching-index.md)

## Sources

- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, American Mathematical Society, 1999, DOI 10.1090/surv/063 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-model-cats.pdf), Definitions 1.1.3–1.1.4, p. 3, and Theorem 5.2.5 and Definition 5.2.7, pp. 125–128; augmented Reedy cofibrant replacement of the constant diagram. Theorem5.2.8 normalized frames is kept distinct.
