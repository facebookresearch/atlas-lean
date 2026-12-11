# A symmetric operator has a self-adjoint extension exactly when its defect indices agree

Let $A$ be a densely defined symmetric operator on a separable complex Hilbert space. Its defect spaces and indices are

$$K_+=\operatorname{Ran}(A+iI)^\perp=\ker(A^*-iI),\qquad K_-=\operatorname{Ran}(A-iI)^\perp=\ker(A^*+iI),\qquad d_\pm=\dim K_\pm,$$

where dimension is Hilbert-space dimension. There exists a self-adjoint operator extending $A$ if and only if $d_+=d_-$. Under the Cayley correspondence this asks for a unitary extension of the isometry from $\operatorname{Ran}(A+iI)$ to $\operatorname{Ran}(A-iI)$. After extending that isometry by continuity to the closures of these ranges, the remaining choice is a unitary map $K_+\to K_-$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [The adjoint of a partial linear map](../adjoint-of-a-partial-linear-map.md)

## Proof depends on

- [The Cayley correspondence on the range of a shifted symmetric operator](cayley-correspondence-on-the-range-of-a-shift.md): for self-adjoint $A$ both nonreal shifts are onto, so the Cayley isometry is unitary. Conversely the two surjective shifts for a unitary Cayley transform imply self-adjointness. Extending the isometry preserves the dense range condition for $I-V$, hence produces an operator extending the given $A$.
- [A complete subspace has an orthogonal projection](../../../../hilbert-spaces/of-complete-space.md): the closed initial and final subspaces each split off their orthogonal complements. A unitary extension on the whole Hilbert space must identify the two complements, and any unitary identification of them completes the isometry.
- [A separable Hilbert space admits a countable Hilbert basis](../../../../hilbert-spaces/separable-hilbert-spaces/exists-countable-hilbert-basis.md): an orthonormal basis of one complement can be matched with a basis of the other when their Hilbert dimensions agree; the linear isometry on finite combinations extends to a unitary.

## Expansion

Attach the nonreal-shift range characterization of self-adjointness for a densely defined symmetric operator (§2.2, Lemmas 2.3 and 2.7, pp. 71, 74–75), not only the bounded-operator Cayley result.

## Related topics

- [Cayley transform of a self-adjoint operator is unitary](../../cayley-transform/mem-unitary-cayley-transform.md): the bounded, everywhere-defined self-adjoint case already has a unitary Cayley transform.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=103), second edition, AMS Graduate Studies in Mathematics 157, §2.6, (2.104), p. 91, the paragraph following Theorem 2.26 and Theorem 2.27, p. 92; §2.2, Lemma 2.3, p. 71, and Lemma 2.7 and Corollary 2.8, pp. 74–75.
