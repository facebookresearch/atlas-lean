# A common-universe rational cochain dictionary

For arbitrary simplicial K choose a common universe U containing its simplices. Let Q_U=ULift^U Q, with its transported field structure, and use ModuleCat^U Q_U and coefficient Q_U in the native linear-Hom and graded-pairing constructions. Applying the canonical ring equivalence Q_U≃Q to function values gives the ordinary rational function cochain algebra C^*(K;Q), naturally in K.

## Proof sketch

The native R:Type v binder and the morphism universe v agree after the common-U choice. The free simplex modules, their diagonal, rational coefficient multiplication and the linear Hom modules are all formed over Q_U in that same category. The ring equivalence to Q preserves finite integer-weighted sums, multiplication and units, so pointwise coefficient transport commutes with the positive cochain differential, simplex pullback and front/back product. Its inverse is the pointwise lift. This is a typed model/scalar dictionary; it does not restrict the ordinary all-K theorem or specialize a literal Type0 Q to a larger native morphism universe.

## Sources

- The exact current native linear Yoneda pairing and Hom cochain interfaces, Native R:Type v at the same v as C morphisms, with arbitrary common-U ModuleCat and explicit scalar transport.
