# Verdier right-localizing classes

For object properties A and B in any category, A is Verdier right-localizing relative to B if each arrow f:X → Y with X in B and Y in A factors as X → Z → Y for an object Z in both A and B.

## Idea

If the two classes do not overlap, the condition forces there to be no arrows in the specified direction. At the other extreme, if the source already belongs to both classes, the identity at the source supplies the first leg.

## Statements

- [The right-localizing factorisation condition](the-right-localizing-factorisation-condition.md) — `CategoryTheory.ObjectProperty.IsVerdierRightLocalizing`.

## In Mathlib

- [Compatibility of localization with a triangulation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Localization/Triangulated.lean#L42 "CategoryTheory.MorphismProperty.IsCompatibleWithTriangulation")
