# Prime types and the generation lemma for intersection typings

Let $\vdash$ be the typing judgment of [system D](../intersection-types/intersection-type-system-d.md) or of [system DΩ](../intersection-types/intersection-type-system-d-omega.md). Read a type as a tree and split every outer conjunction recursively. Discard the leaves $\Omega$; each remaining type variable or entire arrow $B \to C$ contributes itself as one *prime factor*. These variables and arrows are precisely the *prime* types.

**Lemma.** Suppose $\Gamma \vdash t : A$, where $A$ is a prime type.

1. If $t$ is a variable $x$, then $x$ is declared in $\Gamma$ with a type $A'$ of which $A$ is a prime factor.
2. If $t = \lambda x.\, u$, where $x$ is not declared in $\Gamma$ (after renaming the bound variable if needed), then $A = B \to C$ for some types $B$ and $C$ with $\Gamma, x : B \vdash u : C$.
3. If $t = u\, v$, then $\Gamma \vdash v : B$ and $\Gamma \vdash u : B \to A'$ for some types $B$ and $A'$ such that $A$ is a prime factor of $A'$.

## Depends on

- [The intersection type system D](../intersection-types/intersection-type-system-d.md)
- [The intersection type system DΩ](../intersection-types/intersection-type-system-d-omega.md)

## Proof depends on

None.

## Sources

- J.-L. Krivine, *Lambda-Calculus, Types and Models*, translated from the French by R. Cori, revised online edition, 2011, <https://www.irif.fr/~krivine/articles/Lambda.pdf>: Chapter 4, Section 1, the definitions of prime types and of the prime factors of a type before Lemma 4.2, and Lemma 4.2 with the remark that follows it.
