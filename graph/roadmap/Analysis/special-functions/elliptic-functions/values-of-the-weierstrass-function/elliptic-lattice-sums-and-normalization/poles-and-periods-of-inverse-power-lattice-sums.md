# Poles and periods of inverse-power lattice sums

Let $\Lambda=\mathbb Z\omega_1+\mathbb Z\omega_2\subset\mathbb C$, where $\omega_1$ and $\omega_2$ are linearly independent over $\mathbb R$. For an integer $k\ge3$, consider the sum on the complement of the lattice:

$$
F_k(z)=\sum_{\lambda\in\Lambda}\frac{1}{(z-\lambda)^k},\qquad z\notin\Lambda.
$$

This absolutely convergent sum defines a meromorphic function on the plane whose poles are exactly the points of $\Lambda$, each of order $k$. Its full period lattice is $\Lambda$, and its degree as an elliptic function is $k$: in a fundamental parallelogram with the boundary representatives counted once, the total pole multiplicity is $k$. The displayed formula does not assign a finite value at a pole.

The full period lattice is the set of all $w$ for which translation by $w$ leaves the meromorphic function unchanged, not just a chosen lattice of periods (Wilkins, p. 90).

## Depends on

- [Elliptic functions](../../is-elliptic-function.md): a nonconstant meromorphic function with two real-linearly independent periods is elliptic.
- [Lattice-periodic functions](../../is-lattice-periodic.md): the full period lattice consists of all translations preserving the meromorphic function.
- [Elliptic order](../../pole-sets-and-elliptic-order-of-meromorphic-elli/elliptic-order.md): degree counts poles with multiplicity in a half-open fundamental parallelogram for the full period lattice.
- [Pole multiplicity](../../pole-sets-and-elliptic-order-of-meromorphic-elli/pole-multiplicity.md): the order at each pole is its multiplicity.

## Proof depends on

- [Summability of shifted inverse powers on a complex lattice](summability-of-shifted-inverse-powers.md)
- [Reindexing an unordered sum by a bijection](reindexing-an-unordered-sum-by-a-bijection.md)
- [A neighbourhood avoiding the other lattice points](neighbourhood-avoiding-other-lattice-points.md)
- [Separating one term of a summable family](separating-one-term-of-a-summable-family.md)
- [Summability of real inverse powers of lattice norms](summability-of-real-inverse-powers-of-lattice-norms.md)
- [A dominated series of holomorphic functions is holomorphic](../../../../complex-analysis/cauchy-theory/holomorphic-sum-of-dominated-series.md): on $|z|<R$ the terms indexed by $|\lambda|\ge2R$ are bounded by $2^k|\lambda|^{-k}$, giving a holomorphic tail.
- [The order of a periodic function is periodic](../meromorphic-order-at-add.md): any additional period would send the pole at zero to another pole, hence to a lattice point.
- [The translates of a fundamental parallelogram tile the plane](../../fundamental-parallelograms-of-complex-lattices/exists-unique-sub-mem-fundamental-parall.md): the lattice poles constitute one coset, with one representative in each half-open period cell.

## Sources

- Pinned Mathlib: [translation by a group element](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Units/Equiv.lean#L121-L128 "Equiv.addRight"), the additive permutation `Equiv.addRight`.
- David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008, [§9.4](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S9_0708.pdf#page=12), construction of the inverse-power sums and the conclusion on their poles, periods and degree, printed p. 97; §9.3, Proposition 9.11, pp. 96–97, for the holomorphic lattice tail.
- Pinned Mathlib: [shifted inverse-power summability](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Elliptic/Weierstrass.lean#L607) uses $(\lambda-z)^{-k}$, differing by $(-1)^k$ from the summands here, and totalizes the term at a lattice point. [Summability of lattice norm powers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/ZLattice/Summable.lean#L225) supplies the scalar majorant.
