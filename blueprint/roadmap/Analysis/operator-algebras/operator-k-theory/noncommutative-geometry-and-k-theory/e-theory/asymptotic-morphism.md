# Homotopies of asymptotic morphisms

Let $A$ and $B$ be complex C*-algebras, not necessarily unital. Two asymptotic
morphisms $\varphi,\psi:A\to B$ are homotopic if there is an asymptotic morphism
$H:A\to C([0,1],B)$ such that $H_t(a)(0)=\varphi_t(a)$ and
$H_t(a)(1)=\psi_t(a)$ for every $t\geq 1$ and $a\in A$. The defects of $H$
tend to zero in the supremum norm on $C([0,1],B)$. Write $[[A,B]]$ for the
set of asymptotic morphisms modulo this homotopy relation.

## Construction

Constant paths give reflexivity, and reversing the interval gives symmetry.
For transitivity, concatenate two homotopies on the two halves of the interval.
The endpoint equalities make the concatenated paths continuous, and each defect
is bounded by the maximum of the two corresponding defects in supremum norm.

## Depends on

- [Asymptotic star morphisms](../../../norm-estimates-stability-and-cohomology/asymptotic-morphism.md)
- [C*-algebra, not necessarily with an identity element](../../../cstar-algebra-structure/cstar-foundations/cstar-algebra.md)

## Sources

- Bruce Blackadar, K-Theory for Operator Algebras, second edition, Cambridge University Press, 1998 — [checked edition](https://bruceblackadar.com/Mathematics/book6.pdf), Definition 25.1.1 and homotopy discussion.
