# Exponential characteristic

Let $A$ be an additive monoid with a distinguished element $1$. Write $[n]$ for the sum of $n$ copies of $1$, so that $[0]=0$. A natural number $q$ is an **exponential characteristic** of $A$ if either of the following holds:

- $q=1$ and $n\mapsto[n]$ from $\mathbb N$ to $A$ is injective;
- $q$ is prime and, for every $n\in\mathbb N$, $[n]=0$ if and only if $q\mid n$.

The definition does not require a multiplication on $A$.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), §1.4, p. 10, for the convention on fields. The additive-monoid formulation is the pinned definition.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [ExpChar](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/Defs.lean#L330 "ExpChar").
