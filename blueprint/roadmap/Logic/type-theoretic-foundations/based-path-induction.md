# Based path induction

Fix a type $A$ and $a:A$. For $x:A$, write $a=_A x$ for the identity type, with constructor $\mathsf{refl}_a:a=_A a$. Given a family $C(x,p)$ of types for $x:A$ and $p:a=_A x$, and $c:C(a,\mathsf{refl}_a)$, based path induction supplies a term $J(c,x,p):C(x,p)$ for every such $x,p$.

The computation rule is $J(c,a,\mathsf{refl}_a)\equiv c$ judgmentally. The endpoint $x$ varies together with $p$; this rule does not say that all proofs of a fixed equality are equal.

## Depends on

- [Dependent functions and application](dependent-functions-and-application.md)
- [Identity types and reflexivity](identity-types-and-reflexivity.md)

## Proof depends on

None.

## Sources

- The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of Mathematics*, first edition (2013), [book](https://homotopytypetheory.org/book/), §1.12.1, “Path induction” (the based rule).
