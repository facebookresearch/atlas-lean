# Typability in a given context

A pure term carries no type annotations. Asking whether it is typable *in a given context* fixes the types of the variables already declared there, but allows declarations for other free variables. Dowek works with the full λΠ-calculus, including abstractions in type families. Section 2, Proposition 2 identifies the typable pure terms in the empty context with the simply typable ones and gives decidability there; compare [Curry-style λP and simple type assignment](../curry-style-lambda-p-types-exactly-the-simply.md).

In §4, Theorem 2, Dowek states that no algorithm decides typability given a context and a pure term. The proposed reduction uses one fixed context and the [binary Post correspondence problem](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/not-tm2-decidable-pcp-bool.md). Its term tests the same variable on the top words, the bottom words, the identity functions, and the constant functions with value $d$. Dowek claims that it admits a decoration exactly when the Post instance has a solution. This is different from [type checking](../type-checking-in-curry-style-lambda-p-is.md), where the target type is also supplied.

## Objects and erasure

- [Objects of the λΠ-calculus](objects.md)
- [Forms of λΠ-objects](forms-of-objects.md)
- [Content of a λΠ-object](content-of-an-object.md)
- [Typability of a pure term in a context](typability-in-a-context.md)

## The fixed context and its normal terms

- [The λΠ-context for the Post construction](context-for-the-post-construction.md)
- [Huet’s encoding of binary words](huet-word-encoding.md)
- [Post solutions and equality of encoded words](equality-of-encoded-word-compositions.md)
- [The type forced by repeated application to a variable](type-of-a-repeated-application.md)
- [Head symbol of a normal λΠ-term](head-symbol.md)
- [Head symbol after application](head-symbol-after-application.md)
- [Normal terms that give a variable at identity arguments](normal-terms-at-identity-arguments.md)

## From a Post instance to a pure term

- [The pure λ-term of a Post instance](pure-term-of-a-post-instance.md)
- [A Post solution gives a decoration in the fixed context](a-post-solution-gives-a-decoration.md)

## Sources

- Gilles Dowek, “The undecidability of typability in the Lambda-Pi-calculus,” *Typed Lambda Calculi and Applications* (1993), pp. 139–145, [published paper](https://doi.org/10.1007/BFb0037103), [author’s text](https://arxiv.org/pdf/2306.07599v1), §§1–4, especially §2, Proposition 2, and §4, Theorem 2.
