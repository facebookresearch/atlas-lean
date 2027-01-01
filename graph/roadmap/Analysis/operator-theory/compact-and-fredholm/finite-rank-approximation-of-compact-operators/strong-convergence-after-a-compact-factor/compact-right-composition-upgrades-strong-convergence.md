# Compact right composition upgrades strong convergence

Let $K$ be a compact operator on a separable complex Hilbert space $H$; compactness means the image of the unit ball has compact closure. Let $A_n,A:H\to H$ be bounded linear operators. If $A_n$ tends strongly to $A$, meaning $\|(A_n-A)x\|\to0$ for each fixed $x\in H$, then

$$
\|A_nK-AK\|\longrightarrow 0.
$$

In this product $K$ acts first. The conclusion is convergence in operator norm, uniformly over the unit ball of inputs.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Strong convergence of bounded operators](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/strong-convergence-of-operators.md)
- [Uniform convergence of bounded operators](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/uniform-convergence-of-operators.md)

## Proof depends on

- [Singular expansion of a finite-rank operator on a complex Hilbert space](finite-rank-singular-expansion.md)
- [Finite-rank estimate from singular directions](finite-rank-estimate-from-singular-directions.md)
- [Compact operators are norm limits of finite-rank operators](../exists-tendsto-finite-rank-approx.md)
- [Boundedness of a convergent sequence](../../../../sequences-and-series/limits-of-real-sequences/convergent-bounded.md)
- [Uniform boundedness principle (Banach–Steinhaus theorem)](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/uniform-boundedness-principle.md)
- [The operator norm is submultiplicative](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md)

## Sources

- [Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*][teschl2014mathematical], 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §6.2, p. 162, Lemma 6.9, implication (i) ⇒ (ii) and its finite-rank proof; §1.6, pp. 56–57, strong convergence and Lemma 1.14(ii); §5.2, p. 151, norm approximation by finite-rank operators (not read; unverified).

[teschl2014mathematical]: https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=174
