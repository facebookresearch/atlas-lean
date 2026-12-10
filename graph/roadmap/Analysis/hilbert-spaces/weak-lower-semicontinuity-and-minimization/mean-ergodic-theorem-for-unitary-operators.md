# Mean ergodic theorem for a unitary operator

Let $U:H\to H$ be a unitary operator on a complex Hilbert space: $U$ is an invertible linear map preserving the inner product. Write $P$ for the orthogonal projection onto the subspace $\{v\in H:Uv=v\}$. For each $u\in H$, the averages of its iterates converge in norm:

$$
\lim_{N\to\infty}\left\|\frac{1}{N+1}\sum_{j=0}^{N}U^j u-Pu\right\|=0.
$$

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Linear map](../../../Algebra/modules/linear-map.md)
- [Orthogonal and unitary maps between Hilbert spaces](orthogonal-and-unitary-maps.md)
- [Submodule](../../../Algebra/modules/submodule.md)
- [Orthogonal projection](../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md)
- [A complete subspace has an orthogonal projection](../of-complete-space.md)

## Proof depends on

- [A complete subspace has an orthogonal projection](../of-complete-space.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../operator-theory/bounded-operators/hilbert-adjoint-operator.md)

## Expansion

Attach the range–kernel identity for a bounded operator and its adjoint (Hunter and Nachtergaele, Theorem 8.17).

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis* (World Scientific, 2001), [§8.5, Theorem 8.35, equation (8.15), p. 201 and proof on p. 202](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=15).
- John K. Hunter and Bruno Nachtergaele, *Applied Analysis* (World Scientific, 2001), [§8.4, Definition 8.28, p. 199 (unitary operator)](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=13).
- John K. Hunter and Bruno Nachtergaele, *Applied Analysis* (World Scientific, 2001), [§8.3, Theorem 8.17, pp. 194–195 (range and adjoint)](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=8).

## Related topics

- [Von Neumann's mean ergodic theorem](../../../Dynamics/ergodic-theory/von-neumann-mean-ergodic-theorem/tendsto-birkhoff-average-koopman.md)
