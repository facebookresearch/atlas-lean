# Adjoint of a maximal multiplication operator

Let $d\ge1$. Let $\mu$ be a Borel measure on $\mathbb R^d$, that is, a [measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md) on the [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md) with $\mu(K)<\infty$ for every [compact](../../../../Topology/compactness/compact-subsets/compact-subset.md) set $K\subseteq\mathbb R^d$. Let $A:\mathbb R^d\to\mathbb C$ be [measurable](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md). Let $A$ be the [maximal multiplication operator](maximal-multiplication-operator.md) by $A$ on complex [$L^2(\mathbb R^d,d\mu)$](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) with domain $\mathfrak D(A)=\{f\in L^2(\mathbb R^d,d\mu)\mid Af\in L^2(\mathbb R^d,d\mu)\}$. Let $\tilde A$ be the maximal multiplication operator by the conjugate function $x\mapsto A(x)^*$ with domain $\mathfrak D(\tilde A)=\{f\in L^2(\mathbb R^d,d\mu)\mid \tilde Af\in L^2(\mathbb R^d,d\mu)\}$. Then $\mathfrak D(\tilde A)=\mathfrak D(A)$, and the [adjoint](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md) $A^*$ equals $\tilde A$ with $\mathfrak D(A^*)=\mathfrak D(A)$.

## Depends on

- [Maximal multiplication operator on $L^2$](maximal-multiplication-operator.md)
- [Dense domain of a maximal multiplication operator](dense-domain-of-a-maximal-multiplication-operator.md)
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Maximal multiplication operator on $L^2$](maximal-multiplication-operator.md)
- [Dense domain of a maximal multiplication operator](dense-domain-of-a-maximal-multiplication-operator.md)
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014 (the AMS-permitted online edition, PDF SHA-256 ee2cfd1c9fdc41ef5a585ef8e9657dc632f92b557aeb9c052afe5164a02a2917), §2.2, (2.22)–(2.27) and the adjoint conclusion, pp. 68–69; Appendix A.1, p. 298, for Borel measures (finite on compact sets).
