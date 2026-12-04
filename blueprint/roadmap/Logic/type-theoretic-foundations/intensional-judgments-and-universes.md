# Judgments and universes for intensional type theory

The object language here is the fragment of the HoTT book's **second presentation** with variables, cumulative universes, dependent functions, dependent pairs and identity types. A derivation is a tree of inference rules of that language. Its terms and judgments are not the functions, pairs and equality of a host language.

There are three forms of judgment: $\Gamma\;\mathsf{ctx}$ (a well-formed context), $\Gamma\vdash t:A$ (typing) and $\Gamma\vdash t\equiv u:A$ (judgmental equality). To say that $A$ is a type is to derive $\Gamma\vdash A:\mathcal U_i$ for some natural number $i$; equality of types is judgmental equality in a common universe. The empty context is well formed. Extend $\Gamma$ by a fresh $x:A$ when $\Gamma\vdash A:\mathcal U_i$. Thus the types in a context can mention earlier variables, not later ones.

Use the variable, conversion, equality and congruence rules of Appendix A.2.2. Substitution is capture-avoiding and also acts on the declarations following the substituted variable. Write $\mathcal U_i:\mathcal U_{i+1}$; from $A:\mathcal U_i$ one may infer $A:\mathcal U_{i+1}$. Universes classify types directly, without a separate decoding operation. A symbol $\mathcal U$ without a subscript in the rules abbreviates a suitable level, not a universe containing itself.

For type formers use precisely A.2.4 (Π), A.2.5 (Σ) and A.2.10 (identity). Function η is judgmental; pair η is not a judgmental rule. Identity formation is universe-valued. Neither equality reflection nor uniqueness of identity proofs is a rule. Coproducts, natural numbers, other inductive types and univalence are outside this fragment. These choices specify a fragment, not a claim about every presentation of Martin-Löf type theory.

## Expansion

To turn this presentation into a formalization target, first give the raw syntax with binding, its capture-avoiding substitutions, and the mutually defined context, typing and equality judgments for the specified rule set. Account separately for the congruence rules suppressed typographically in the appendix. An encoding must distinguish a derivable object-language judgment from an equality in the metatheory. Merely wrapping a host language's functions, pairs or propositional equality does not give those judgments.

## Sources

- The Univalent Foundations Program, [*Homotopy Type Theory: Univalent Foundations of Mathematics*](https://homotopytypetheory.org/book/), first edition (2013), Appendix A.2, especially A.2.1–A.2.5 and A.2.10; Chapter 1 notes on intensional equality and the choice of uniqueness rules. Only the indicated type formers are selected here.
