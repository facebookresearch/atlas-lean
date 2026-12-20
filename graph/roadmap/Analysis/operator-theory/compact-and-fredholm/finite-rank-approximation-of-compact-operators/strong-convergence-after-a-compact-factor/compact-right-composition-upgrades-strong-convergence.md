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

## Proof depends on

- [Finite-rank estimate from singular directions](finite-rank-estimate-from-singular-directions.md)
- [Compact operators are norm limits of finite-rank operators](../exists-tendsto-finite-rank-approx.md)
- [Uniform boundedness principle (Banach–Steinhaus theorem)](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/uniform-boundedness-principle.md)
- [The operator norm is submultiplicative](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md)

## Expansion

Attach the complex finite-rank singular expansion (6.7) from Theorem 6.7, p. 161, used for the approximants in the proof of Lemma 6.9, p. 162.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=174), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.2, p. 162, Lemma 6.9, implication (i) ⇒ (ii) and its finite-rank proof; §1.6, pp. 56–57, strong convergence and Lemma 1.14(ii); §5.2, p. 151, norm approximation by finite-rank operators.

## Related topics

- [Singular value expansion of a compact operator](../../ill-posed-problems-and-regularization/regularization-of-ill-posed-linear-equations/singular-value-expansion-of-a-compact-operator.md): the linked page states the expansion for real Hilbert spaces; (6.7) is used here on a complex space.
