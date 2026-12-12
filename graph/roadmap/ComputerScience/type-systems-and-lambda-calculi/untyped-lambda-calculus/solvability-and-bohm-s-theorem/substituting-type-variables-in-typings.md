# Substituting types for type variables preserves intersection typings

Let $\vdash$ be the typing judgment of [system D](../intersection-types/intersection-type-system-d.md) or of [system DΩ](../intersection-types/intersection-type-system-d-omega.md). Let $X_1, \dots, X_k$ be distinct type variables and $U_1, \dots, U_k$ types of the same system. For a type $A$, write $A[U_1/X_1, \dots, U_k/X_k]$ for the type obtained by replacing in $A$ each occurrence of $X_i$ by $U_i$ ($1 \le i \le k$), and for a context $\Gamma$ write $\Gamma[U_1/X_1, \dots, U_k/X_k]$ for the context obtained by this replacement in each of its types.

**Proposition.** If $\Gamma \vdash t : A$, then $\Gamma[U_1/X_1, \dots, U_k/X_k] \vdash t : A[U_1/X_1, \dots, U_k/X_k]$.

## Depends on

- [The intersection type system D](../intersection-types/intersection-type-system-d.md)
- [The intersection type system DΩ](../intersection-types/intersection-type-system-d-omega.md)

## Proof depends on

None.

## Sources

- J.-L. Krivine, *Lambda-Calculus, Types and Models*, translated from the French by R. Cori, revised online edition, 2011, <https://www.irif.fr/~krivine/articles/Lambda.pdf>: Chapter 4, Section 1, subsection "βη-reduction": the notation $A[U_1/X_1, \dots, U_k/X_k]$ and $\Gamma[U_1/X_1, \dots, U_k/X_k]$, and Proposition 4.28, which the text says holds for both systems D and DΩ.
