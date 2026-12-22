# Finite-rank estimate from singular directions

Let $H$ be a separable complex Hilbert space, with the inner product linear in the second argument. For an integer $N\ge0$, suppose a finite-rank linear operator $F:H\to H$ is given by

$$
Fx=\sum_{j=1}^N s_j\langle v_j,x\rangle u_j,
$$

where $s_j>0$ and $(v_j)$ and $(u_j)$ are orthonormal families (within each family the inner products are $1$ on the diagonal and $0$ off it). If $A_n:H\to H$ are bounded linear operators with $\|A_n x\|\to0$ for every fixed $x\in H$, then

$$
\|A_n F\|^2\le\sum_{j=1}^N s_j^2\|A_n u_j\|^2\longrightarrow0.
$$

The norm on the left is the operator norm, with $F$ acting first. For $N=0$, both sums are empty and $F=0$.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md): the same finite family of directions is used for every $n$.
- [Strong convergence of bounded operators](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/strong-convergence-of-operators.md): the limit operator is zero.

## Proof depends on

- [Orthogonal vectors summing to a unit vector](../../../../hilbert-spaces/vector-identities-and-inequalities/pythagoras-for-finitely-many-pairwise-orthogonal/sum-norm-sq-eq-one-of-norm-sum-eq-one.md): for a unit input $y$, take the orthogonal vectors $\langle v_j,y\rangle v_j$ together with the residual $y-\sum_j\langle v_j,y\rangle v_j$. The finite Bessel bound (1.11) controls the sum of the squared input coefficients, without assuming the $v_j$ span $H$.
- [Normed vector space](../../../../banach-spaces/normed-spaces/normed-space.md): use the triangle inequality and absolute homogeneity on the sum with terms $s_j\langle v_j,x\rangle A_n u_j$.
- [Cauchy–Schwarz for finite sums](../../../../../Algebra/big-operators/cauchy-schwarz-for-finite-sums/statement.md): use the real sequences $|\langle v_j,x\rangle|$ and $s_j\|A_n u_j\|$. No orthogonality of the images $A_n u_j$ is required.
- [The operator norm as the infimum of uniform bounds](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-of-a-bounded-linear-map/the-operator-norm-as-the-infimum-of-uniform-boun.md): take the square root of the sum on the right as a uniform bound (`ContinuousLinearMap.opNorm_le_bound`).
- `Filter.Tendsto.pow`, `Filter.Tendsto.const_mul` and `tendsto_finsetSum` give the limit of the fixed finite sum from convergence at each $u_j$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=174), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), [§1.1, Lemma 1.1, (1.8)–(1.9), pp. 44–45](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=56) and [finite Bessel inequality (1.11), p. 45](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=57); [§1.2, separability convention, p. 48](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=60); [§1.6, strong convergence (1.50), p. 56](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=68); [§6.2, Theorem 6.7, (6.7), p. 161](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=173) and [the finite-rank estimate in the proof of Lemma 6.9, (i) ⇒ (ii), p. 162](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=174).
- Mathlib, [`ContinuousLinearMap.opNorm_le_bound`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Basic.lean#L195-L197 "ContinuousLinearMap.opNorm_le_bound").
- Mathlib, [`Filter.Tendsto.pow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Monoid.lean#L843-L845 "Filter.Tendsto.pow"), [`Filter.Tendsto.const_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Monoid/Defs.lean#L132-L134 "Filter.Tendsto.const_mul") and [`tendsto_finsetSum`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Monoid.lean#L940-L944 "tendsto_finsetSum") (the additive form of `tendsto_finsetProd`).
