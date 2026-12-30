# A closed operator and its adjoint modulus have the same range

Let $A$ be a densely defined closed linear operator on a separable complex Hilbert space $H$, and let $B=|A^*|=(AA^*)^{1/2}$ be the modulus of its adjoint. Then

$$\{Ax:x\in D(A)\}=\{By:y\in D(B)\}.$$

This is equality of the two ranges as sets, not only of their closures. Neither range is assumed closed.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): domains are part of the operators; the range consists of values on that domain.
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): separability refers to the Hilbert norm topology.
- [Polar decomposition of a closed densely defined operator](../../spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md): defines the modulus $|T|=(T^*T)^{1/2}$, applied to $T=A^*$.
- [Closedness of the adjoint, and the closure as the double adjoint](../../symmetric-and-closed-unbounded-operators/adjoint-is-closed-and-closure-is-double-adjoint.md): $A^{**}=A$, so $(A^*)^*A^*=AA^*$.

## Proof depends on

- [Closedness of the adjoint, and the closure as the double adjoint](../../symmetric-and-closed-unbounded-operators/adjoint-is-closed-and-closure-is-double-adjoint.md): $A^*$ is closed and densely defined, and $A^{**}=A$, since $A$ is closed.
- [Polar decomposition of a closed densely defined operator](../../spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md): apply polar decomposition to $A^*$, writing $A^*=VB$, where $V$ is a bounded partial isometry, $D(B)=D(A^*)$, and $\|By\|=\|A^*y\|$ on that domain. Thus $\ker B=\ker A^*$ and $V^*V$ is the orthogonal projection onto $(\ker B)^\perp$: $V$ preserves inner products there and kills its orthogonal complement.
- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): for $x\in H$, testing $\langle A^*y,x\rangle=\langle By,V^*x\rangle$ for $y\in D(B)$ shows that $x\in D(A^{**})$ exactly when $V^*x\in D(B^*)=D(B)$; then $Ax=BV^*x$. This gives the first range inclusion. Conversely fix $y\in D(B)$. Since $y-V^*Vy\in\ker B\subset D(B)$, also $V^*Vy\in D(B)$ and $BV^*Vy=By$. The domain identity just proved gives $Vy\in D(A)$ and $A(Vy)=By$. Thus every value on the right is attained on the left.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=151), AMS Graduate Studies in Mathematics 157 (2014), §4.3, Problem 4.7, printed p. 139. Equality of the actual ranges is posed as an exercise in Problem 4.7; the modulus and polar partial isometry are introduced in (4.30)–(4.35), pp. 138–139.
