# Conserved expectation of a strongly commuting observable

Let $H$ and $A$ be self-adjoint operators on a separable complex Hilbert space. Suppose that they commute strongly: every bounded Borel function of $H$ commutes with every bounded Borel function of $A$. For each real time $t$ put $U(t)=e^{-itH}$.

The evolution preserves the full domain of the observable, $U(t)D(A)=D(A)$. For $x\in D(A)$ one has

$$A U(t)x=U(t)Ax,\qquad \langle U(t)x,A U(t)x\rangle=\langle x,Ax\rangle.$$

Thus a unit vector in $D(A)$ has the same expectation of $A$ at every time. There is no need to assume $x\in D(H)$ or that either operator is bounded.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md): self-adjointness includes equality of the adjoint domains, not just symmetry on a test space.
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): the separability hypothesis is on the ambient Hilbert space.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): bounded Borel functions of each self-adjoint operator are defined through its spectral resolution. Strong commutation is a condition on the two calculi, not just a formal commutator on a common core.

## Proof depends on

- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): use the maximal square-integrability domain and the bounded truncations of the identity symbol. The unitary $U(t)$ commutes with each spectral projection of $A$, hence preserves each vector’s scalar spectral measure; it also commutes with each truncation, so the commutation passes to $A$ on $D(A)$.
- [The unitary exponential of a self-adjoint operator](unitary-exponential-and-its-domain.md): apply the inclusion at $-t$ as well to get equality of domains. Since $U(t)$ is unitary, pairing its two images gives the original inner product.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=220), second edition, AMS Graduate Studies in Mathematics 157, §8.1, Theorem 8.1 (Noether), (8.7) and proof, p. 208. For the meaning of commutation and the expectation computation see §4.2, (4.26)–(4.29), pp. 137–138, and Lemma 4.5, p. 136.
