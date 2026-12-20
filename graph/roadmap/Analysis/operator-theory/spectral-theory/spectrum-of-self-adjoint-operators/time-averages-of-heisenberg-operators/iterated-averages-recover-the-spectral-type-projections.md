# Iterated averages recover the spectral type projections

Let $A$ be self-adjoint on a separable complex Hilbert space $H$. Let $K_n$ be bounded operators, each compact relative to $A$, with $K_n v\to v$ in norm for every $v\in H$. Let $P^{\rm pp}$ be the orthogonal projection onto the closed span of the eigenvectors of $A$ and $P^{\rm c}=I-P^{\rm pp}$. For every $\psi\in H$ one has the norm limits

$$\lim_{n\to\infty}\lim_{T\to\infty}\frac1T\int_0^T e^{itA}K_n e^{-itA}\psi\,dt=P^{\rm pp}\psi,$$

$$\lim_{n\to\infty}\lim_{T\to\infty}\frac1T\int_0^T e^{itA}(I-K_n)e^{-itA}\psi\,dt=P^{\rm c}\psi.$$

The time limit is taken for each fixed $n$ before sending $n$ to infinity. The $K_n$ are not assumed to be projections.

## Depends on

- [Compactness relative to a self-adjoint generator](compactness-relative-to-a-self-adjoint-generator.md)
- [An operator in the Heisenberg picture](an-operator-in-the-heisenberg-picture.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Orthogonal projection](../../../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Long-time average retains whole eigenvalue blocks](long-time-average-retains-whole-eigenvalue-blocks.md): apply the block limit to $K_n$; the complementary average is the original vector minus this average and does not require $I-K_n$ to be relatively compact.
- [Uniform boundedness principle (Banach–Steinhaus theorem)](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/uniform-boundedness-principle.md): the common operator-norm bound controls the tail left after restricting to finitely many eigenspace components.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed., §5.2](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=166), hypotheses of Theorem 5.8, p. 152; Theorem 5.9 and Corollary 5.10, (5.23)–(5.25), p. 154. The corollary states the two iterated limits; its proof is posed as an exercise in Problem 5.8, p. 154. The uniform pure-point truncation used as an input here is (5.20), p. 153.
