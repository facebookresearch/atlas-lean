# Step-indexed binary logical relation and contextual approximation

For the simply typed lambda calculus with iso-recursive types, the step-indexed binary logical relation $\mathcal{E}_k[A]$ on pairs of terms is compatible with all term constructors and adequate (if two closed terms of base type are related at every index and the first terminates, so does the second, with the same result). Hence logically related terms are contextually approximate; this is the soundness half of Ahmed's characterization.

## Proof depends on

- [Step-indexed unary logical relation for recursive types](step-indexed-unary-logical-relation-for.md)

## Expansion

Two statement prerequisites remain:

- Contextual approximation for this calculus: specify the well-typed one-hole program contexts that close both terms. The first term approximates the second when, in every such context, termination with the first term plugged into the hole implies termination with the second plugged into the same hole. See D. Dreyer, A. Ahmed, and L. Birkedal, "Logical Step-Indexed Logical Relations", Logical Methods in Computer Science 7(2:16), 2011, doi:10.2168/LMCS-7(2:16)2011, Section 2.1, Definition 2.1, pp. 4–5.
- The step-indexed binary logical relation for this calculus: specify the value and term relations at each type and index, including $\mathcal{E}_k[A]$, and their extension to open terms using pairs of closing substitutions that assign related values. For the corresponding constructions in the polymorphic calculus, see Section 4.3 and Definition 4.20 of the same article.

## Depends on

- [Types with iso-recursive types](../iso-recursive-types/ty.md)
- [Terms of the lambda calculus with iso-recursive types](../iso-recursive-types/tm.md)
- [Values of the lambda calculus with iso-recursive types](../iso-recursive-types/value.md)
- [Typing for the lambda calculus with iso-recursive types](../iso-recursive-types/has-type.md)
- [Call-by-value reduction with fold and unfold](../iso-recursive-types/step.md)
- [Call-by-value termination for iso-recursive types](../iso-recursive-types/cbv-termination-for-iso-recursive-types.md)

## Sources

- A. Ahmed, "Step-indexed syntactic logical relations for recursive and quantified types", *ESOP 2006*, LNCS 3924, Springer, 2006
