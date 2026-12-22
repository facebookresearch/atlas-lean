# Reciprocal spectral values for the inverse on a dense range

Let $A:D(A)\to H$ be a closed, densely defined linear operator on a separable complex Hilbert space $H$. Suppose $A$ is injective and $\operatorname{Ran}(A)$ is dense. The inverse here is the partial operator on $D(A^{-1})=\operatorname{Ran}(A)$ given by $A^{-1}(Ax)=x$. For $z\in\mathbb C\setminus\{0\}$,

$$ z\in\sigma(A)\quad\Longleftrightarrow\quad z^{-1}\in\sigma(A^{-1}). $$

Moreover $A$ and $A^{-1}$ have the same eigenvectors at these reciprocal values: for a nonzero $v\in H$, $v\in D(A)$ and $Av=zv$ if and only if $v\in D(A^{-1})$ and $A^{-1}v=z^{-1}v$. Neither surjectivity nor self-adjointness of $A$ is assumed, and the equivalence makes no assertion at zero.

Here $\sigma(T)$ is the complement of the resolvent set. A point $z$ is in that set precisely when $T-zI:D(T)\to H$ is bijective with bounded inverse $R_T(z)$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md): the operator has a specified dense domain.
- [Closedness of a partial linear map](closed-partial-linear-map.md): closedness refers to the operator graph, not to the domain.
- [Range of a linear map as a subspace of its target](../../../../Algebra/modules/range-linear-map.md): the range is the domain of the partial inverse.
- [Eigenvector of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md): the eigenvector condition uses the indicated domain for each operator.
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): the Hilbert space has a countable dense subset, as in the source's standing convention.
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md): the resolvent test requires the shifted map from its specified domain onto $H$ to be one-to-one and onto; $A$ itself need only be injective with dense range.

## Proof depends on

- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): if $R=R_A(z)$ exists, set $B=-zAR$. Since $AR=I+zR$, the formula $B=-zI-z^2R$ makes boundedness on $H$ clear; the first formula puts its values in $\operatorname{Ran}(A)$. For $h\in H$ one has $(A^{-1}-z^{-1}I)Bh=(A-zI)Rh=h$. Conversely, write $y=Ax$ with $x\in D(A)$: $B(A^{-1}-z^{-1}I)y=AR(A-zI)x=y$. Thus $B$ is the resolvent of $A^{-1}$ at $z^{-1}$. Interchange $A$ and $A^{-1}$ for the reverse implication: swapping the graph coordinates preserves closedness, and the inverse has dense range $D(A)$. Applying the partial inverse to an eigenvector equation gives the corresponding reciprocal equation.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=98), second edition, AMS Graduate Studies in Mathematics 157, §2.4, Lemma 2.18, (2.92) and proof, p. 86. The closed-operator hypothesis and resolvent convention are at the beginning of §2.4, (2.69)–(2.71), p. 83; the separable complex Hilbert-space convention is on p. 66.
- Pinned Mathlib: [domain and graph of the partial inverse](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/LinearPMap.lean#L1054-L1089), [closedness under inversion of an injective partial map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/LinearPMap.lean#L173-L175), and [spectral inversion for units of an algebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Spectrum/Basic.lean#L218-L220 "spectrum.inv_mem_iff"). The unit theorem does not cover an inverse defined only on a dense range. Pinned Physlib: [resolvent-set convention for partial Hilbert operators](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/SpectralTheory/Basic.lean#L624-L642 "LinearPMap.mem_resolventSet_iff").
