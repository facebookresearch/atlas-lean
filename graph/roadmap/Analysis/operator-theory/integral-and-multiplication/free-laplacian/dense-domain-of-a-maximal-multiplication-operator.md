# Dense domain of a maximal multiplication operator

Let $d\ge1$. Let $\mu$ be a Borel measure on $\mathbb R^d$. Let $A:\mathbb R^d\to\mathbb C$ be [measurable](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md). Let $A$ be the [maximal multiplication operator](maximal-multiplication-operator.md) by $A$ on complex [$L^2(\mathbb R^d,d\mu)$](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) with domain $\mathfrak D(A)=\{f\in L^2(\mathbb R^d,d\mu)\mid Af\in L^2(\mathbb R^d,d\mu)\}$. Then $\mathfrak D(A)$ is dense in $L^2(\mathbb R^d,d\mu)$.

## Depends on

- [Maximal multiplication operator on $L^2$](maximal-multiplication-operator.md)
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Maximal multiplication operator on $L^2$](maximal-multiplication-operator.md)
- Teschl §2.2, p. 66, the $\Omega_n=\{x\in\mathbb R^d\mid |A(x)|\le n\}\nearrow\mathbb R^d$ truncation with $f_n=\chi_{\Omega_n}f$ and dominated convergence following (2.15).

## Expansion

Prove dominated convergence in $L^2$ and the $\Omega_n$ truncation details (Teschl §2.2, p. 66, following (2.15)).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §2.2, (2.15) and the density argument following it, p. 66.
