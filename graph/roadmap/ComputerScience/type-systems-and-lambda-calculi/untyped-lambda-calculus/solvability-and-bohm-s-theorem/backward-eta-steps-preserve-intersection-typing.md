# Backward η-steps preserve intersection typings up to instantiation

Let $\vdash$ be the typing judgment of [system D](../intersection-types/intersection-type-system-d.md) or of [system DΩ](../intersection-types/intersection-type-system-d-omega.md). Suppose that $t'$ is obtained from the term $t$ by [one η-reduction step](../beta-reduction-and-confluence/eta-reduction-and-beta-eta-conversion.md), that is, by contracting one η-redex $\lambda x.\, s\, x$, with $x$ not free in $s$, to $s$. Suppose $\Gamma \vdash t' : A$, and let $X_1, \dots, X_k$ be the type variables that occur in $\Gamma$ or in $A$.

**Proposition.** For all types $U_1, \dots, U_k$ of the same system, each of the form $V \to W$,

$$\Gamma[U_1/X_1, \dots, U_k/X_k] \vdash t : A[U_1/X_1, \dots, U_k/X_k],$$

where $A[U_1/X_1, \dots, U_k/X_k]$ and $\Gamma[U_1/X_1, \dots, U_k/X_k]$ are obtained by replacing each occurrence of $X_i$ by $U_i$ in $A$ and in the types of $\Gamma$.

## Depends on

- [The intersection type system D](../intersection-types/intersection-type-system-d.md)
- [The intersection type system DΩ](../intersection-types/intersection-type-system-d-omega.md)
- [η-reduction and βη-conversion](../beta-reduction-and-confluence/eta-reduction-and-beta-eta-conversion.md)

## Proof depends on

- [Prime types and the generation lemma for intersection typings](generation-lemma-for-intersection-typings.md)
- [Substituting types for type variables preserves intersection typings](substituting-type-variables-in-typings.md)

## Sources

- J.-L. Krivine, *Lambda-Calculus, Types and Models*, translated from the French by R. Cori, revised online edition, 2011, <https://www.irif.fr/~krivine/articles/Lambda.pdf>: Chapter 4, Section 1, subsection "βη-reduction": Proposition 4.29, which the text says holds for both systems D and DΩ, and its proof, by induction on the length of $t$ and then on the length of $A$, through Lemma 4.2 and Proposition 4.28.
