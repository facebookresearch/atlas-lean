# Adjoint of a maximal multiplication operator

Let $d\ge1$. Let $\mu$ be a Borel measure on $\mathbb R^d$. Let $A:\mathbb R^d\to\mathbb C$ be [measurable](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md). Let $A$ be the [maximal multiplication operator](maximal-multiplication-operator.md) by $A$ on complex [$L^2(\mathbb R^d,d\mu)$](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) with domain $\mathfrak D(A)=\{f\in L^2(\mathbb R^d,d\mu)\mid Af\in L^2(\mathbb R^d,d\mu)\}$. Let $\tilde A$ be the maximal multiplication operator by the conjugate function $x\mapsto A(x)^*$ with domain $\mathfrak D(\tilde A)=\{f\in L^2(\mathbb R^d,d\mu)\mid \tilde Af\in L^2(\mathbb R^d,d\mu)\}$. Then $\mathfrak D(\tilde A)=\mathfrak D(A)$, and the [adjoint](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md) $A^*$ equals $\tilde A$ with $\mathfrak D(A^*)=\mathfrak D(A)$.

## Depends on

- [Maximal multiplication operator on $L^2$](maximal-multiplication-operator.md)
- [Dense domain of a maximal multiplication operator](dense-domain-of-a-maximal-multiplication-operator.md)
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Maximal multiplication operator on $L^2$](maximal-multiplication-operator.md)
- [Dense domain of a maximal multiplication operator](dense-domain-of-a-maximal-multiplication-operator.md)
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- Teschl §2.2, pp. 68–69, (2.23)–(2.27): the formal adjoint computation, the $h\in\mathfrak D(A^*)$ equation, and the $\Omega_n$ truncation.

## Expansion

Prove the $\Omega_n$ truncation details, $L^2$ dominated convergence, measurability of the conjugate $A(x)^*$, and the vanishing of an $L^2$ function orthogonal to all of $L^2$ (Teschl §2.2, pp. 68–69, (2.25)–(2.27)).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §2.2, (2.22)–(2.27) and the adjoint conclusion, pp. 68–69.
