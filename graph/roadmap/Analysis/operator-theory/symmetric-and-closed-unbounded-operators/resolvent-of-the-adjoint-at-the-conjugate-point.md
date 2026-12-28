# Resolvent of the adjoint at the conjugate point

Let $A:D(A)\subseteq H\to H$ be a closed densely defined operator on a separable complex Hilbert space; symmetry is not assumed. Write $z\in\rho(A)$ when $A-zI:D(A)\to H$ is bijective and its inverse $R_A(z)$ is bounded on $H$. Then

$$z\in\rho(A)\quad\Longleftrightarrow\quad \overline z\in\rho(A^*).$$

At every such $z$ the bounded operators satisfy

$$R_{A^*}(\overline z)=R_A(z)^*.$$

## Depends on

- [Spectrum and eigenvalues of a closed operator](../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md): the resolvent set $\rho$ of a closed densely defined operator.
- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): $A^*$ is the Hilbert adjoint with its own domain.
- [Closedness of a partial linear map](../spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md): the graph of the given operator is closed in the product Hilbert space.
- [Adjoint of a bounded operator between Hilbert spaces](../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): the adjoint on the right is the everywhere-defined adjoint of a bounded operator.
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): the separability convention is that of the source.

## Proof depends on

- [Adjoint and closure of the inverse of a densely defined operator](adjoint-and-closure-of-the-inverse.md): apply the inverse-adjoint identity to $B=A-zI$, which is injective and onto when $z\in\rho(A)$. The defining pairing gives $D(B^*)=D(A^*)$ and $B^*=A^*-\overline z I$. Thus $(B^*)^{-1}=(B^{-1})^*$ is bounded and everywhere defined, so $B^*$ is bijective.
- [Closedness of the adjoint, and the closure as the double adjoint](adjoint-is-closed-and-closure-is-double-adjoint.md): closedness and density of $A$ give a closed densely defined $A^*$ and $A^{**}=A$. Applying the forward implication to $A^*$ at $\overline z$ proves the reverse inclusion.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=95), AMS Graduate Studies in Mathematics 157 (2014), §2.4, (2.69)–(2.73), p. 83: the shifted inverse, its adjoint and the conjugation of the resolvent set. The adjoint-of-inverse and double-adjoint rules are §2.2, Lemma 2.4(ii)–(iii), pp. 73–74; the separability convention follows Theorem 1.5 on p. 48.
- Pinned Physlib, [`LinearPMap.resolventSet` and `LinearPMap.mem_resolventSet_iff`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/SpectralTheory/Basic.lean#L626-L642), for the definition of a resolvent point of a partial operator only.
- Pinned Mathlib, [resolvent membership under star and conjugation of the spectrum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Spectrum/Basic.lean#L275-L287): in the algebra of bounded Hilbert-space endomorphisms, star is the adjoint. These algebraic results do not state the resolvent-operator identity for a possibly unbounded operator on its own domain.
