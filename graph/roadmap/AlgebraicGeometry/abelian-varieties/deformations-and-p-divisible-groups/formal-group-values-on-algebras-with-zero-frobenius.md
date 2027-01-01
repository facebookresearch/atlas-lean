# Formal group values on algebras with zero Frobenius

Let $p$ be prime and $R$ a commutative ring with $p$ nilpotent. Work on commutative nonunital $R$-algebras $N$ with $N^k=0$ for some $k$. A formal group is an abelian-group-valued functor on these algebras preserving short exact sequences and filtered unions of subalgebras. Let $H$ be such a group whose underlying set functor is naturally a subfunctor of $N\mapsto\operatorname{Hom}_{R\text{-alg}}(E,N)$ for some nonunital commutative $R$-algebra $E$.

If $pN=0$ and $x^p=0$ for every $x\in N$, then $pH(N)=0$. The hypothesis concerns individual powers, not the vanishing of every product of $p$ elements.

## Depends on

- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)
- [Natural transformation](../../../CategoryTheory/categories-and-functors/natural-transformation.md)
- Algebra maps need not preserve a unit. The subfunctor hypothesis gives a natural injection of sets, not an assertion that addition in $H$ is pointwise addition of algebra maps.
- For a strictly pro-representable target, a filtered union of maps from quotients $E/J_j$ embeds in the maps from $E$ by precomposition with the quotient maps.

## Proof depends on

- The augmentation ideal in $(R/pR)[X_1,\ldots,X_s]/(X_1^p,\ldots,X_s^p)$ is nilpotent and has a basis of nonconstant monomials with individual exponents less than $p$.
- A permutation of order dividing a prime $p$ has orbits of size one or $p$. An invariant vector in a module with permuted basis has constant coefficients on each orbit.
- Under the natural injection into algebra maps the identity element maps to the zero map, by naturality from the zero algebra.

## Expansion

Check the elementwise nilpotence condition against the source. Reduce by filtered unions and exactness to a truncated polynomial augmentation ideal. Use $p$ disjoint blocks of its variables, add the images of a point in the $p$ blocks using the formal group law, then identify the blocks. Before identification the sum is invariant under cyclic permutation. Evaluate the corresponding algebra map at each $e\in E$ and handle the two orbit sizes separately.

## Sources

- T. Zink, *Lectures on p-Divisible Group*, Bielefeld lecture notes, 2011, for the vanishing of multiplication by $p$ on these test algebras.
