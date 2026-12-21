# Uniqueness of the normalized Weierstrass function

Let $\Lambda=\mathbb Z\omega_1+\mathbb Z\omega_2\subset\mathbb C$, where $\omega_1$ and $\omega_2$ are linearly independent over $\mathbb R$. Write $\wp_\Lambda$ for the Weierstrass function given off $\Lambda$ by

$$
\wp_\Lambda(z)=\frac1{z^2}+\sum_{\lambda\in\Lambda\setminus\{0\}}\left(\frac1{(z-\lambda)^2}-\frac1{\lambda^2}\right).
$$

Among the nonconstant elliptic functions $f$ with full period lattice $\Lambda$ and degree two, $\wp_\Lambda$ is the unique one satisfying

$$
\lim_{z\to0}\left(f(z)-\frac1{z^2}\right)=0.
$$

Here the limit is punctured and degree counts poles with multiplicity in one period cell. The conclusion is equality as meromorphic functions, hence pointwise equality at every $z\notin\Lambda$.

The full period lattice is the set of all $w$ for which translation by $w$ leaves the meromorphic function unchanged, not just a chosen lattice of periods (Wilkins, p. 90).

## Depends on

- [The Weierstrass $\wp$ function](weierstrass-p-function.md)
- [Elliptic functions](../../is-elliptic-function.md)
- [Lattice-periodic functions](../../is-lattice-periodic.md)
- [Periods of a nonconstant meromorphic function](../../fundamental-parallelograms-of-complex-lattices/periods-of-a-nonconstant-meromorphic-function.md)
- [Elliptic order](../../pole-sets-and-elliptic-order-of-meromorphic-elli/elliptic-order.md)
- [Pole multiplicity](../../pole-sets-and-elliptic-order-of-meromorphic-elli/pole-multiplicity.md)

## Proof depends on

- [The order of a periodic function is periodic](../meromorphic-order-at-add.md): a period must carry the pole at zero to another lattice pole.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): on a sufficiently small closed disc about zero there is no other lattice point. The tail of the regularized series is bounded termwise by a constant times $|\lambda|^{-3}$, a summable majorant; the finitely many remaining regular terms are continuous.
- [Uniform limits of continuous functions are continuous](../../../../../Topology/uniform-spaces/uniform-limit-theorem.md): the regular part is continuous at zero, where each summand with $\lambda\ne0$ vanishes. Its limit there is zero, not merely finite.
- [$\wp - c$ is elliptic](../is-elliptic-function-weierstrass-p-sub.md): put $c=0$ to use the periodicity of $\wp_\Lambda$ in translating its local behavior at zero.
- [$\wp - c$ has a double pole at each lattice point](../meromorphic-order-at-weierstrass-p-sub-o.md): put $c=0$ to obtain the double poles of $\wp_\Lambda$ on the lattice.
- [$\wp - c$ is analytic off the lattice](../analytic-at-weierstrass-p-sub.md): put $c=0$ for holomorphy of $\wp_\Lambda$ away from those poles.
- [The translates of a fundamental parallelogram tile the plane](../../fundamental-parallelograms-of-complex-lattices/exists-unique-sub-mem-fundamental-parall.md): the double pole forced at zero accounts for the whole pole degree of the competing function.
- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/riemann-removable-singularity.md): the difference has a finite limit at zero and at its period translates, so it extends across those points.
- [The normal form of a pole-free elliptic function is constant](../../elliptic-functions-without-poles-are-constant.md): the entire periodic difference is constant; the normalization fixes its value at zero.
- [A bound for the regularized Weierstrass summand](regularized-weierstrass-summand-bound.md)
- [Summability above the rank of a discrete subgroup](../../../../sequences-and-series/convergence/convergence-tests/summable-inverse-powers-on-a-lattice/summability-above-the-rank-of-a-discrete-subgrou.md)
- [Laurent-series classification of isolated singularities](../../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/laurent-series-classification-of-isolated-singularities.md)

## Expansion

Summability of $\sum_{\lambda\in\Lambda\setminus\{0\}}|\lambda|^{-s}$ for every real $s>2$ (Wilkins, pp. 96–97; pinned Mathlib, `ZLattice.summable_norm_rpow`).

## Related topics

- [Lattice points in coordinates](../mem-lattice-iff-repr.md)
- [Liouville's theorem for bounded entire functions](../../../../complex-analysis/entire-functions/liouville-type-theorems/liouville-theorem-for-bounded-entire-functions.md)

## Sources

- David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008, [§9.4](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S9_0708.pdf#page=14), Lemma 9.12 and proof, printed p. 99; regularized series on p. 97 and its normalization on p. 98.
- Pinned Mathlib: [isolating one lattice summand](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Elliptic/Weierstrass.lean#L270) and [analyticity after that summand is omitted](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Elliptic/Weierstrass.lean#L775) apply to the regular part at zero. The [value of the omitted-term function at zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Elliptic/Weierstrass.lean#L258-L259) is zero.
