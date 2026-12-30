# The cyclic subspace of a vector for a projection-valued measure is unitarily equivalent to $L^2$ of its spectral measure

Let $P$ be a projection-valued measure on the Borel sets of $\mathbb R$ acting on a complex Hilbert space $H$, let $x\in H$, and let $\mu(B)=\|P(B)x\|^2$, a finite Borel measure of total mass $\|x\|^2$. For a bounded Borel function $h$ write $h(P)$ for its spectral integral. The *cyclic subspace* $H_x$ of $x$ is the closed linear span of the vectors $P(B)x$ over Borel sets $B$. Then:

1. $\|h(P)x\|^2=\int|h|^2\,d\mu$ for every bounded Borel $h$, and $h(P)x\in H_x$;
2. the map $h\mapsto h(P)x$ extends uniquely to a unitary operator $U:L^2(\mu)\to H_x$;
3. for bounded Borel $f$ and $h\in L^2(\mu)$, $f(P)Uh=U(fh)$; in particular $f(P)x=Uf$, where $f$ is read as an element of $L^2(\mu)$, and $x=U1$;
4. $\langle Uh,v\rangle=\langle Uh,Qv\rangle$ for $v\in H$, where $Q$ is the orthogonal projection onto $H_x$, and $\langle Uh,Ug\rangle=\int\overline h\,g\,d\mu$.

For a self-adjoint operator $A$ with projection-valued measure $P_A$, this applies with $P=P_A$ and $h(P)=h(A)$.

## Depends on

- [Projection-valued measures](projection-valued-measures.md)
- [Spectral integration against a projection-valued measure](spectral-integration-against-a-pvm.md): the spectral integrals $h(P)$, with their multiplicativity and adjoint rule.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](unbounded-self-adjoint-and-trace-class-operators.md): the projection-valued measure of a self-adjoint operator.

## Proof depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md): completeness of $H_x$, for the extension of the isometry.
- [Simple functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-simple-functions-in-lp/lp-simple-functions-dense.md): with $p=2$.
- [Unique bounded extension of a bounded linear map from a dense subspace](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/bounded-extension-from-a-dense-subspace.md): extending $h\mapsto h(P)x$ to $L^2(\mu)$; norms, hence inner products, pass to limits.
- [Multiplication operator on $L^2$](../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md): $h\mapsto fh$ is bounded on $L^2(\mu)$ for bounded Borel $f$.
- [Closed subspaces as ranges of orthogonal projections](../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): the projection $Q$ onto $H_x$.
- A bounded Borel $h$ is a uniform limit of simple functions, so $h(P)x$ is a norm limit of combinations of the $P(B)x$ (plain text).

## Related topics

- [Changing the generator of a cyclic spectral model](../spectral-theorem-for-bounded-self-adjoint-operat/changing-the-cyclic-generator.md): the canonical cyclic model for a bounded self-adjoint operator with a cyclic vector.

## Expansion

- Formalize the $L^2$ model of the cyclic subspace of a vector.

## Sources

- The result is derived here.
