# Lifting the Hodge quotient of a formal p-divisible group

Let $p$ be prime. Let $R\twoheadrightarrow R_0$ be a surjection of commutative rings with $p$
nilpotent in $R$ and divided powers $\gamma$ on its kernel $I$. Use the nilpotence condition on
**products**: for some $b\ge 1$, for every $s\ge 1$ and all positive indices $n_1,\ldots,n_s$,

$$
\prod_{j=1}^s\gamma_{n_j}(x_j)=0
\qquad\text{if }x_1,\ldots,x_s\in I\quad\text{and}\quad\sum_{j=1}^s n_j\ge b.
$$

Let $X_0$ be a formal $p$-divisible group over $R_0$. Write $D$ and $D_0$ for the values of its
Grothendieck–Messing crystal on $R\twoheadrightarrow R_0$ and $R_0\xrightarrow{1}R_0$,
respectively. Use the crystal identification $R_0\otimes_R D\simeq D_0$. For a formal group $Y$
over $A$, write $\operatorname{Lie}(Y)$ for its value on the $A$-module $A$ with zero
multiplication. The Hodge filtration in quotient form is the surjection
$q_0:D_0\twoheadrightarrow\operatorname{Lie}(X_0)$.

A lift of this quotient consists of a surjection $q:D\twoheadrightarrow U$ onto a finite
projective $R$-module and an identification $R_0\otimes_R U\simeq\operatorname{Lie}(X_0)$ under
which $R_0\otimes_R q$ is $q_0$. An isomorphism of lifts is an isomorphism of the targets
respecting the identifications and carrying one quotient map to the other **with $D$ fixed**.

The Hodge quotient gives a bijection between the following sets:

- isomorphism classes of formal $p$-divisible groups $X$ over $R$ equipped with an isomorphism
  $X_{R_0}\simeq X_0$, with isomorphisms required to respect this marking;
- isomorphism classes of lifts of $q_0$.

The image of a marked lift is its Hodge surjection $D\twoheadrightarrow\operatorname{Lie}(X)$,
using the marking to identify the reduction with $q_0$.

## Depends on

- [Rigidity of homomorphisms from a formal p-divisible group](formal-p-divisible-rigidity.md),
  for the formal group convention and reduction of functors
- [The Hodge sequence in a Dieudonné crystal value](dieudonne-crystal-hodge-sequence.md),
  for crystal base change and the Hodge quotient notation
- [Divided-power operations on an ideal](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/divided-powers-on-ideals/operations-on-an-ideal.md)
- [Nilpotence of a divided-power structure](../../../RingTheory/ideals-and-constructions/nilpotent/is-pdnilpotent.md),
  with the [divided-power ideals](../../../RingTheory/ideals-and-constructions/nilpotent/dpow-ideal.md)

## Proof depends on

- [The Hodge sequence in a Dieudonné crystal value](dieudonne-crystal-hodge-sequence.md),
  for the quotient on the $p$-divisible tower in the constant positive height case
- [Eventual vanishing of the individual divided powers](../../../RingTheory/ideals-and-constructions/nilpotent/exists-dpow-eq-zero.md),
  for the bound on individual operations in the Hodge sequence
- [Torsion exhaustion on nilpotent test algebras](torsion-exhaustion-on-nilpotent-test-algebras.md)
- [Transporting marked lifts across a reduction square](transporting-marked-lifts-across-a-reduction-square.md)
- [Kernels of quotient lifts with fixed source](kernels-of-quotient-lifts-with-fixed-source.md)
- Zink's correspondence between nilpotent displays and formal $p$-divisible groups, compatible with reduction, including the realization of the torsion kernels by the associated tower.
- Crystal comparison (Zink, Theorem 2.50): for the fixed display corresponding to $X_0$, use a comparison on the thickening compatible with reduction and identifying the display quotient of each lift with the group's Hodge quotient via the tangent identification.
- Display deformation theorem (Zink, Theorem 2.53): marked display lifts are classified by lifts of the display quotient on the fixed display crystal value, with the product nilpotence hypothesis.

## Expansion

Check the scope of the display correspondence and both comparisons against the source, including the quotient convention. Use the product bound, not just the bound on individual divided powers. On square-zero tests the finite tangent inclusions stabilize, giving the Lie target. Choose the display of the special fibre once. Transport the markings through reduction and the lifted quotients through the fixed crystal comparison. Check that the resulting square commutes on every marked lift. No automorphism of the source depending on the lift is allowed.

## Sources

- T. Zink, [*Lectures on p-Divisible Group*](https://www.math.uni-bielefeld.de/~zink/pDivGr1.pdf),
  Bielefeld lecture notes, PDF of 22 September 2011, Definitions 1.10 and 1.20, pp. 6 and 10,
  the nilpotence condition after Definition 1.41, p. 19, Definition 1.50 and Corollary 1.52,
  pp. 23–24, Theorem 2.32, p. 42, Definitions 2.45–2.46, p. 51, Theorem 2.50 and Definitions
  2.51–2.52, pp. 53–54,
  Theorem 2.53, p. 54 (quotient convention), and Theorem 2.54, p. 55 (formal groups).
