# Cancellation on a formal p-divisible source

Let $p$ be prime and $R$ a commutative ring with $p$ nilpotent. Work on commutative nonunital $R$-algebras $N$ with $N^k=0$ for some $k$. A formal group is an abelian-group-valued functor on these algebras preserving short exact sequences and filtered unions of subalgebras. Let $H$ be such a group whose underlying set functor is naturally a subfunctor of $N\mapsto\operatorname{Hom}_{R\text{-alg}}(E,N)$ for some nonunital commutative $R$-algebra $E$.

Let $G$ be a formal group in coordinates: its underlying pointed set functor is $N\mapsto N^d$ for a finite $d\ge0$, with origin zero. Write $f=(f_1,\ldots,f_d)$ for the tuple of power series with zero constant terms giving multiplication $[p]_G$ by $p$. Assume each variable $T_i$ is nilpotent modulo $(f_1,\ldots,f_d)$ in $R[[T_1,\ldots,T_d]]$.

For homomorphisms $u,v:G\to H$ one has

$$
u\circ[p]_G=v\circ[p]_G\quad\Longrightarrow\quad u=v.
$$

## Depends on

- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)
- [Natural transformation](../../../CategoryTheory/categories-and-functors/natural-transformation.md)
- Algebra maps need not preserve a unit. The subfunctor hypothesis gives a natural injection of sets, not an assertion that addition in $H$ is pointwise addition of algebra maps.
- For a strictly pro-representable target, a filtered union of maps from quotients $E/J_j$ embeds in the maps from $E$ by precomposition with the quotient maps.
- [Evaluation of a formal group law on nilpotent points](../fake-elliptic-curves/qmformal-module/nil-mul.md),
  for the group operation in coordinates

## Proof depends on

- [Injective substitution for a nilpotent coordinate fibre](injective-substitution-for-a-nilpotent-coordinate-fibre.md)
- [Yoneda lemma, covariant form](../../../CategoryTheory/categories-and-functors/yoneda-lemma-and-representable-functors/yoneda-lemma.md),
  for testing cancellation of multiplication by $p$ on the truncated coordinate algebras
- A compatible family of polynomials without constant term modulo successive powers of the variable ideal determines a unique series without constant term.

## Expansion

Check the source and target assumptions against the source. Evaluate the images of $u,v$ on the universal tuple in the augmentation ideal of $R[T_1,\ldots,T_d]/(T_1,\ldots,T_d)^j$ for each $j\ge1$. For each $e\in E$, evaluation at $e$ gives compatible truncations. Precomposition by $[p]_G$ substitutes $f$ in these series. Use injectivity of substitution rather than surjectivity on the points of an individual test algebra. For $d=0$ the source is trivial.

## Sources

- T. Zink, *Lectures on p-Divisible Group*, Bielefeld lecture notes, 2011, for cancellation on a formal group in coordinates.
