# First resolvent identity for a closed operator

Let $A:D(A)\to H$ be a closed linear operator with dense domain in a complex Hilbert space $H$. Write $I$ for the identity on $H$. For $z\in\mathbb C$, the condition $z\in\rho(A)$ means that $A-zI:D(A)\to H$ is bijective and that its inverse $R_A(z)=(A-zI)^{-1}$ is bounded as a map from $H$ to $H$.

For all $z,w\in\rho(A)$, the following identity holds on $H$:

$$R_A(z)-R_A(w)=(z-w)R_A(z)R_A(w).$$

The product applies $R_A(w)$ first. The parameters may coincide, and $A$ need not be bounded or self-adjoint.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md)
- [Closedness of a partial linear map](closed-partial-linear-map.md)
- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md): the definition of $\rho(A)$ there for separable $H$ is used here without a separability assumption.
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Equality of functions on the whole domain](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/equality-of-functions-on-the-whole-domain/equality-of-functions-on-the-whole-domain.md): both inverse maps act on all of $H$ and take values in $D(A)$.

## Sources

- Emmanuel Kowalski, [*Spectral theory in Hilbert spaces*](https://people.math.ethz.ch/~kowalski/spectral-theory.pdf#page=75), ETH Zürich, FS 2009, §4.1, Definition 4.1, p. 57, and §4.5, Definition 4.34 and Proposition 4.35(2), pp. 70–71. The proposition states the identity and commutation using $R_z(A)=(zI-A)^{-1}=-R_A(z)$ and leaves their proof as an exercise.
- Pinned Physlib, `LinearPMap.resolvent` and `LinearPMap.resolventSet` in `Physlib.QuantumMechanics.Operators.SpectralTheory.Basic`, lines 106 and 626–642, and [the identity in the sign and order used here](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/SpectralTheory/Basic.lean#L852-L882 "LinearPMap.resolvent_sub'").
