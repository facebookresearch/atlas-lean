# Pfenning: partial polymorphic type inference is undecidable

Filling in the missing type annotations of a partially annotated polymorphic program is undecidable, because the problem is as hard as second-order unification.

**Theorem (Pfenning, 1993).** Consider System F terms in which some type abstractions, type applications or type annotations are replaced by placeholders, and the partial type reconstruction problem that asks whether the placeholders can be instantiated so that the resulting term is well typed. This problem is recursively equivalent to second-order unification and is therefore undecidable. The same holds for partial type reconstruction in System F-omega, and undecidability persists for inputs in which only type applications are omitted.

## Expansion

A formalization fixes partially annotated terms and the notion of a completion, and gives reductions in both directions. From a partially annotated term, the typing constraints are read off as a second-order unification problem over the type language; conversely an instance of second-order unification is encoded as a term whose completions correspond to its unifiers.

The generation lemma for System F typing is needed to justify that the constraints extracted are exactly the solvability conditions, and the encoding must ensure that completions cannot avoid the encoded constraints by using unrelated instantiations.

Key unstated prerequisites needed before this node is ready for formalization:

- Partially annotated System F terms and the notion of a well-typed completion.
- Second-order unification and its undecidability.
- The constraint extraction and encoding establishing recursive equivalence in both directions.

## Depends on

- [Curry-style System F](../system-f/curry-style-system-f/curry-style-system-f.md)

## Proof depends on

- [Typability and type checking in System F are undecidable](../system-f/curry-style-system-f/typability-and-type-checking-in-system-f-are.md)
- [Semi-unification is undecidable](../system-f/curry-style-system-f/semi-unification-is-undecidable.md)
- [Curry-style System F](../system-f/curry-style-system-f/curry-style-system-f.md)

## Sources

- F. Pfenning, "On the undecidability of partial polymorphic type reconstruction", Fundamenta Informaticae 19(1–2), 1993, 185–199, [https://doi.org/10.3233/FI-1993-191-208](https://doi.org/10.3233/FI-1993-191-208) (main theorem — reduction from second-order unification).
