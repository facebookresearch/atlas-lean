# Rigidity of homomorphisms from a formal p-divisible group

Let $p$ be prime and $R\twoheadrightarrow R_0$ a surjection of commutative rings with kernel $I$.
Suppose there are integers $n,m\ge 1$ such that $p^nR=0$ and $a^{p^m}=0$ for every $a\in I$.
No divided powers on $I$ are required.

Use the following conventions for formal groups over $R$:

- The test objects are commutative nonunital $R$-algebras $N$ with $N^k=0$ for some $k\ge 1$.
  A formal group is a functor on these algebras with values in abelian groups that takes short
  exact sequences to short exact sequences and preserves filtered unions of subalgebras.
  Homomorphisms are natural transformations. Reduction to $R_0$ restricts the functor to
  $R_0$-algebras viewed as $R$-algebras.
- A formal $p$-divisible group $G$ in coordinates is a formal group whose underlying set functor
  is isomorphic to $N\mapsto N^d$ (a Cartesian power for some finite $d$), with the identity at
  the origin and the following condition. If $f_1,\ldots,f_d$ are the power series
  for multiplication by $p$, each $T_i$ must be nilpotent in
  $R[[T_1,\ldots,T_d]]/(f_1,\ldots,f_d)$.
- A formal group $H$ is strictly pro-representable if its underlying set functor has the form
  $N\mapsto\varinjlim_j\operatorname{Hom}_{R\text{-alg}}(C^+/J_j,N)$, with nonunital algebra maps.
  Here $C^+$ is the kernel of an augmentation $C\to R$ of an $R$-algebra, and the $J_j$ form a
  descending sequence of ideals of $C$ contained in $C^+$. Each $C^+/J_j$ is nilpotent and finite
  as an $R$-module. There is a sequence of submodules $U_j\subseteq C^+$ with $C^+/U_j$ finite
  projective over $R$, such that every $J_j$ contains some $U_i$ and every $U_j$ contains some $J_i$.

For such $G$ and $H$, write $G_0$ and $H_0$ for their reductions. The map

$$
\operatorname{Hom}_R(G,H)\longrightarrow\operatorname{Hom}_{R_0}(G_0,H_0)
$$

is injective. Thus a specified homomorphism on the reduction has at most one lift.

## Depends on

- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)
- [Natural transformation](../../../CategoryTheory/categories-and-functors/natural-transformation.md)
- [Evaluation of a formal group law on nilpotent points](../fake-elliptic-curves/qmformal-module/nil-mul.md),
  for the group operation in coordinates

## Proof depends on

- [Yoneda lemma, covariant form](../../../CategoryTheory/categories-and-functors/yoneda-lemma-and-representable-functors/yoneda-lemma.md),
  for testing cancellation of multiplication by $p$ on the truncated coordinate algebras
- [Cancellation on a formal p-divisible source](cancellation-on-a-formal-p-divisible-source.md)
- [Formal group values on algebras with zero Frobenius](formal-group-values-on-algebras-with-zero-frobenius.md)
- In a commutative algebra killed by $p$, the $p^j$-power map is additive. Its kernel is an ideal, also for a nonunital algebra.
- In a short exact sequence of abelian groups, the product of annihilators of the outer groups annihilates the middle group.

## Expansion

Check the nilpotence bounds against the source. If a homomorphism vanishes after reduction, exactness puts its value on $N$ in $H(IN)$. Set $M=IN$. On $M/pM$ filter by the kernels of the successive $p^j$-power maps for $0\le j\le m$. This exhausts the quotient because each element of $I$ has zero $p^m$-th power. The successive factors have zero Frobenius, as do $p^jM/p^{j+1}M$ for $1\le j<n$, which have zero multiplication. Thus $p^{m+n-1}$ kills all these homomorphism values uniformly in $N$. Cancel multiplication by $p$ on the source repeatedly.

## Sources

- T. Zink, [*Lectures on p-Divisible Group*](https://www.math.uni-bielefeld.de/~zink/pDivGr1.pdf),
  Bielefeld lecture notes, PDF of 22 September 2011, §1, pp. 1–3 (Proposition 1.1 and Definitions
  1.2–1.3), Definition 1.20, p. 10, Definitions 1.24–1.26, pp. 12–13, Lemma 1.49 and Definition
  1.50, pp. 23–24, Theorem 1.51 and Corollary 1.53, pp. 24–25, and Lemma 1.55, p. 25.
