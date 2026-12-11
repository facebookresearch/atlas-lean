# A pure codimension-one analytic germ has one equation generating its vanishing ideal

Let $(X,p)$ be a germ through $p\in\mathbb C^n$ of an analytic subvariety of pure complex codimension one. There is a holomorphic germ $f\in\mathcal O_p$ such that

$$(X,p)=(\{f=0\},p),\qquad I_p(X)=(f).$$

Here $I_p(X)$ consists of all holomorphic germs vanishing on $X$ near $p$, and pure codimension one means that a representative has complex dimension $n-1$ at each of its regular points. Thus the chosen equation divides every vanishing germ. It need not have nonzero differential at a singular point, and an arbitrary equation with the same zero set need not generate $I_p(X)$. This is a local statement, not global principality on the ambient open set.

## Depends on

- [Holomorphic Germs At](../../rings-of-convergent-power-series/holomorphic-germs-at.md)
- [Vanishing Ideal](../../analytic-nullstellensatz/vanishing-ideal.md)
- [Zero Set](../../analytic-nullstellensatz/zero-set.md)
- [Ideal of a ring](../../../../../RingTheory/commutative-rings/ideal.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Regularity after a linear change of coordinates](../../rings-of-convergent-power-series/exists-is-regular-in-z1-comap-equiv.md): translate to the origin and choose a regular coordinate for a nonzero germ vanishing on the analytic set.
- [Weierstrass preparation theorem](../../weierstrass-preparation.md): start from a monic fiber polynomial whose zero set contains the given germ.
- [Is Connected set Of ne zero](../is-connected-set-of-ne-zero.md): off the zero set of the discriminant the base is connected. For each connected sheet component take the monic product over its distinct fiber values; its symmetric coefficients are holomorphic there and bounded locally at the exceptional set.
- [Argument principle on a closed disc](../../../cauchy-theory/argument-principle/argument-principle-closed-ball-general.md): small circles around zeros in the exceptional fibers show that each zero of a continued factor is approached by zeros from the complement of the discriminant.

## Expansion

Attach the bounded continuation of the component factors across the discriminant, the density step for their product, and divisibility of every vanishing germ requested in Exercise 6.6.3, pp. 188–190.

## Related topics

- [The analytic Nullstellensatz](../../analytic-nullstellensatz/vanishing-ideal-zero-set-eq-radical.md): the analytic Nullstellensatz identifies the radical of an ideal; it does not itself assert a principal generator for all pure codimension-one germs.
- [A Noetherian integral domain is a unique factorization domain if and only if every height-one prime ideal is principal](../../../../../RingTheory/factorization-domains/noetherian-domain-ufd-iff-height-one-primes-principal.md): the abstract height-one-prime criterion applies to primes, while this analytic germ need not be irreducible.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §6.6, Theorem 6.6.1 and proof, pp. 188–189, with the generator step set as Exercise 6.6.3 on p. 190. Pure dimension is Definition 6.5.7, p. 186.
