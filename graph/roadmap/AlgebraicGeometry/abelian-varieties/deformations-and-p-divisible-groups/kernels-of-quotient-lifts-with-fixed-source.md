# Kernels of quotient lifts with fixed source

Let $R\twoheadrightarrow R_0$ be a surjection of commutative rings, let $D$ be finite projective over $R$ and write $\bar D=R_0\otimes_R D$. Fix a surjection $q_0:\bar D\to U_0$ onto a finite projective $R_0$-module. A lift is a surjection $q:D\to U$ onto a finite projective module together with an isomorphism $a:\bar U\to U_0$ satisfying $a\bar q=q_0$. Identify lifts only by target isomorphisms respecting both maps, with the identity on $D$.

Taking kernels bijects these classes with direct summands $H\subseteq D$ whose reduction in $\bar D$ is $\ker q_0$. Given an isomorphism $c:D'\to D$ and a reduced quotient $q'_0$ on $\bar D'$ with $q_0\bar c=b q'_0$ for a target isomorphism $b$, transport sends $H$ to $c^{-1}H$ and $(q,a)$ to $(qc,b^{-1}a)$.

## Depends on

- [Projectivity via the canonical free cover](../../../Algebra/modules/finite-presentations-of-modules/projective-modules-and-the-canonical-free-cover.md)
- [Kernel of a linear map](../../../Algebra/modules/kernel-linear-map.md)
- [Quotient module](../../../Algebra/modules/quotient-module.md)

## Proof depends on

- [Lifting a map from a projective module through a surjection](../../../Algebra/modules/finite-presentations-of-modules/projective-lifting.md), applied to the identity of the target.
- [First isomorphism theorem for modules](../../../Algebra/modules/first-isomorphism-theorem-modules.md)
- [Uniqueness for the quotient module](../../../Algebra/modules/quotient-module-map-uniqueness.md)

## Expansion

Check that the source comparison in the application is fixed before varying the lift. Reduce a splitting of the quotient, rather than assuming reduction preserves arbitrary kernels. A summand gives the quotient $D/H$, and its marking is forced by $q_0$. Check the two transport formulas by composing with $c$ and reducing.

## Sources

- T. Zink, *Lectures on p-Divisible Group*, for the marked deformation problem.
