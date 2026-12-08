# The model of direct diagrams and its colimit adjunction

Let M be an ordinary model category with all U-small limits/colimits and chosen functorial factorizations. For every U-small direct J, M^J has the model structure with objectwise weak equivalences and fibrations. A map A→B is a cofibration (respectively trivial cofibration) precisely when A(j)⊔_{L_jA}L_jB→B(j) is so for every j. Colim_J is left Quillen, left adjoint to the constant-diagram functor.

## Proof sketch

Induct on degree. At a successor stage the previous lifts specify the
relative latching corner; the lift at this degree is then the original
model-category lift. For factorization, use the intermediate diagram already
constructed below that degree and factor the induced map from the relative
latching corner to the target value. Use the two functorial factorizations
for the two weak factorization systems. At limits take the compatible union.
The same induction shows that relative trivial cofibrations are objectwise
weak equivalences, and the retract argument identifies the trivial
cofibrations. The constant functor preserves fibrations and trivial
fibrations since they are objectwise, so colimit is left Quillen.

## Depends on

- [Direct index categories](direct-index-category.md)
- [An ordinary model-category structure](../model-and-enriched-tensor-foundations/ordinary-model-category.md)
- [Complete and cocomplete category context](../model-and-enriched-tensor-foundations/complete-and-cocomplete-category-context.md)

## Expansion

Construct the two latching factorizations and prove the colimit adjunction.

## Sources

- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, AMS (1999) — [published source](https://doi.org/10.1090/surv/063), Theorem 5.1.3, Proposition 5.1.4, Corollaries 5.1.5–6 and complete induction proof, printedpp 120–123.
