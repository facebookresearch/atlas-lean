# Weyl sequences at the boundary of the resolvent set of a closed operator

Let $A:D(A)\to H$ be a closed, densely defined linear operator on a separable complex Hilbert space. Write $\rho(A)$ for the set of $w\in\mathbb C$ for which $A-wI:D(A)\to H$ is bijective with bounded inverse on $H$, and $\sigma(A)=\mathbb C\setminus\rho(A)$. For $z\in\mathbb C$, consider the condition that there are $u_n\in D(A)$ with

$$\|u_n\|=1\quad\text{and}\quad\|(A-zI)u_n\|\longrightarrow0.$$

If such a sequence exists, then $z\in\sigma(A)$. Conversely, every $z\in\partial\rho(A)$ admits such a sequence. The converse is asserted at boundary points, not at every interior spectral value of an arbitrary closed operator. No weak convergence or orthogonality of the $u_n$ is required.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md): the vectors must belong to the actual domain $D(A)$.
- [Closedness of a partial linear map](../partial-hilbert-operators/closed-partial-linear-map.md): closedness concerns the graph in the Hilbert-space product.
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md): the frontier of the open resolvent set consists of spectral points approachable from the resolvent set.

## Proof depends on

- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): if $R(z)=(A-zI)^{-1}$ were bounded and everywhere defined, then $1=\|u_n\|\le\|R(z)\|\,\|(A-zI)u_n\|$, a contradiction. At a boundary point choose $w_n\in\rho(A)$ tending to $z$. The lower bound (2.91) gives $\|R(w_n)\|\to\infty$ because $z\in\sigma(A)$. By the supremum defining the operator norm one can choose unit $f_n$ with $\|R(w_n)f_n\|\to\infty$, without assuming that the norm is attained.
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): put $u_n=R(w_n)f_n/\|R(w_n)f_n\|$ after discarding any initial zero denominator. Its norm is one and it lies in $D(A)$. The triangle inequality applied to $(A-zI)u_n=(A-w_nI)u_n+(w_n-z)u_n$ bounds its norm by $1/\|R(w_n)f_n\|+|w_n-z|$, which tends to zero.

## Expansion

Attach the resolvent-norm lower bound (2.91) of Theorem 2.16 for closed, possibly unbounded operators, which turns approach to a boundary point through the resolvent into norm growth.

## Related topics

- [Approximate eigenvalue of an operator](is-approximate-eigenvalue.md): the bounded-operator notion has the same residual condition but no proper operator domain.
- [Weyl's criterion for self-adjoint operators](mem-spectrum-iff-is-approximate-eigenval-2.md): for bounded self-adjoint operators the characterization applies throughout the spectrum, not just its boundary.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=98), second edition, AMS Graduate Studies in Mathematics 157, §2.4, Lemma 2.17 and proof, p. 86, using Theorem 2.16 and (2.91), pp. 85–86. Definitions (2.69)–(2.71) and the closed-operator convention are on p. 83; the Hilbert space convention is on p. 66.
- Pinned Physlib, [resolvent points give a positive lower bound on the shifted operator](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/SpectralTheory/Basic.lean#L655-L656 "LinearPMap.resolventSet_subset_regularityDomain") and [openness of the resolvent set](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/SpectralTheory/Basic.lean#L681-L692 "LinearPMap.resolventSet_isOpen"). These do not give the stated norm growth by themselves.
