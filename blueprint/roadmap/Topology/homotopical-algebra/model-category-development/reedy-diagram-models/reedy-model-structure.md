# The Reedy model structure with functorial factorization

Let C be an ordinary model category with all small limits and colimits and specified functorial factorizations, and B a small strict Reedy category. C^B has the Reedy model structure: weak equivalences are objectwise; (trivial) cofibrations are detected by all relative latching maps; (trivial) fibrations by all relative matching maps. Its factorizations are functorial.

## Proof sketch

Construct diagrams and lifts by induction on object degrees. At each successor stage, the relative latching and matching universal maps turn the desired lift into a base-model lift. Factor the map $X_b⊔_{L_bX}L_bZ→Y_b×_{M_bY}M_bZ$ using the specified base factorization. Unique Reedy factorization supplies all maps through lower degrees and their coherence. At limits use the compatible previously assigned diagram data. Objectwise weak equivalences and the lifting/retract argument give both model weak factorization systems.

## Depends on

- [An ordinary model-category structure](../model-and-enriched-tensor-foundations/ordinary-model-category.md)
- [Strict Reedy category](reedy-category.md)
- [Latching and matching diagrams of a Reedy category](reedy-latching-and-matching.md)

## Sources

- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, American Mathematical Society, 1999, DOI 10.1090/surv/063 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-model-cats.pdf), Definitions 1.1.3–1.1.4, p. 3, for the hypotheses on C; Theorem 5.2.5, pp. 125–126, for the Reedy structure and its functorial factorizations; Remarks5.2.3 and Example5.2.4.
