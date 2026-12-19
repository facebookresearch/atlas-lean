# Henglein / Kfoury–Tiuryn–Urzyczyn: Milner–Mycroft typability is undecidable

Allowing a recursive function to be used at different types inside its own body makes ML type inference undecidable: the problem is equivalent to semi-unification.

**Theorem (Henglein; Kfoury, Tiuryn and Urzyczyn, 1993).** Consider the Milner–Mycroft calculus, that is, ML with the typing rule for recursive definitions in which the recursive occurrences of the defined identifier may be instantiated at different types (polymorphic recursion). Deciding whether a given program of this calculus is typable is recursively equivalent to the semi-unification problem, and is therefore undecidable. Restricting the recursive occurrences to be used monomorphically recovers the ordinary Hindley–Milner system, whose typability is decidable and admits principal types.

## Expansion

Both directions of the equivalence are reductions. From a program one generates a system of inequations whose solutions are exactly the typings, which requires a generation lemma for the Milner–Mycroft rules; from an instance of semi-unification one builds a program typable precisely when the instance is solvable.

A formalization needs the Milner–Mycroft typing rules, the semi-unification problem, the two reductions, and the statement that the ordinary let-polymorphic fragment is unaffected, so the undecidability is attributable exactly to polymorphic recursion.

Key unstated prerequisites needed before this node is ready for formalization:

- The Milner–Mycroft typing rule for recursive definitions and its generation lemma.
- The semi-unification problem with its undecidability.
- The two reductions establishing recursive equivalence of typability and semi-unification.

## Depends on

- [Existence of principal type schemes](../hindley-milner-type-inference/exists-is-principal-scheme.md)

## Proof depends on

- [Semi-unification is undecidable](../system-f/curry-style-system-f/semi-unification-is-undecidable.md)
- [Existence of principal type schemes](../hindley-milner-type-inference/exists-is-principal-scheme.md)
- [Typability and type checking in System F are undecidable](../system-f/curry-style-system-f/typability-and-type-checking-in-system-f-are.md)

## Sources

- F. Henglein, "Type inference with polymorphic recursion", ACM Transactions on Programming Languages and Systems 15(2), 1993, 253–289, [https://doi.org/10.1145/169701.169692](https://doi.org/10.1145/169701.169692) (Section 4 — equivalence with semi-unification and undecidability).
