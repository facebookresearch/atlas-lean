# Grouplike elements of a coalgebra

Let $R$ be a commutative semiring with identity and $A$ an $R$-module whose addition is
that of a commutative monoid. Suppose $A$ is an $R$-coalgebra, with coassociative
comultiplication $\Delta:A\to A\otimes_R A$ and counit $\varepsilon:A\to R$.
An element $b\in A$ is **grouplike** if

$$
\varepsilon(b)=1\qquad\text{and}\qquad \Delta(b)=b\otimes b.
$$

This definition does not require a multiplication on $A$.

## Sources

- Mathlib, `IsGroupLikeElem`.
