# Equivariant monoid homomorphism

Let $\varphi\colon M \to N$ be a homomorphism of monoids, let $M$ act on a monoid $A$ and $N$ act on a monoid $B$ by multiplicative endomorphisms. A *$\varphi$-equivariant monoid homomorphism* $f\colon A \to B$ is a monoid homomorphism with $f(m \cdot a) = \varphi(m) \cdot f(a)$ for all $m \in M$ and $a \in A$. For $\varphi$ the identity of a group $M$ acting on groups $A$ and $B$, these are the *admissible* (or $M$-) homomorphisms of $M$-groups: group homomorphisms $f$ with $f({}^\alpha a) = {}^\alpha f(a)$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Chapter 6, "Groups with operators", p. 97.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`MulDistribMulActionHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Hom.lean#L603 "MulDistribMulActionHom").
