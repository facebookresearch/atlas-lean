# The exact bridge from linear Hom to additive Hom cochains

For a nonnegative chain complex of rational modules and coefficient Q, forgetting the scalar structure of the existing linear Hom cochain complex gives the existing generic Hom cochain complex in additive groups, with C=Module(Q). The isomorphism is identity on the underlying Q-linear morphisms in every degree. This forgetful passage preserves kernels, images, quotients and cohomology and reflects quasi-isomorphisms of rational-linear cochain maps.

## Proof sketch

Make the common-U lifted-rational choice in the coefficient/function dictionary; the native object and scalar below are Q_U, then transported to Q. Both native functors use the same source morphism groups and the same positive precomposition differential; only the target category differs. Componentwise identity gives the cochain isomorphism after forgetting Q-scalars. The kernel, image and quotient of a Q-linear differential have their usual underlying additive groups, giving the exact cohomology comparison. An underlying additive-group isomorphism of a Q-linear map is a Q-linear isomorphism because its inverse respects the scalar equation. Do not invoke fully faithfulness of a different source-category forgetting functor.

## Depends on

- [A common-universe rational cochain dictionary](lifted-rational-function-cochain-dictionary.md)

## Proof depends on

- [Linear Hom Cochain Complex Functor](../../../../../../../Algebra/not-yet-classified/linear-hom-cochain-complex/linear-hom-cochain-complex-functor.md)
- [Hom Cochain Complex Functor](../../../../../../../CategoryTheory/homological-algebra/cochain-pairings-and-coefficient-comparisons/contravariant-hom-cochains-of-natural-index-chai/hom-cochain-complex-functor.md)

## Sources

- Stephen Halperin, Lectures on minimal models, Mémoires de la SMF (N.S.) 9–10 (1983) — [source edition](https://smf.emath.fr/system/files/filepdf/MSMF_1983_2_9-10__1_0_0.pdf), Definition14.1 and Theorem14.6 pp178–182; the actual coefficient/cochain objects of Theorem14.18 pp185–186.
