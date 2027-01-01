# Bounded pointwise convergence for spectral integrals

Let $P$ be a [projection-valued measure](../../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md) on $\mathbb R$ with its [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md) acting on a complex separable [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) $H$, and write $P(f) = \int_{\mathbb R} f(\lambda)\, dP(\lambda)$ for the [spectral integral](../../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md) of a bounded Borel function $f : \mathbb R \to \mathbb C$. If $(f_k)_{k=1}^{\infty}$ is a sequence of bounded Borel functions on $\mathbb R$ with $\sup_k \|f_k\|_\infty < \infty$ and $f : \mathbb R \to \mathbb C$ is a bounded Borel function such that $f_k(\lambda) \to f(\lambda)$ for every $\lambda \in \mathbb R$, then $P(f_k) \to P(f)$ strongly on $H$: for every $\psi \in H$,

$$\lim_{k \to \infty} \|P(f_k)\psi - P(f)\psi\| = 0.$$

## Depends on

- [Projection-valued measures](../../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)

## Expansion

- Prove that for every bounded Borel function $g : \mathbb R \to \mathbb C$ and every $\psi \in H$, $\|P(g)\psi\|^2 = \int_{\mathbb R} |g(\lambda)|^2\, d\mu_\psi(\lambda)$, where $\mu_\psi(\Omega) = \langle \psi, P(\Omega)\psi \rangle$ (Teschl, 2014, Section 3.1, Equation (3.18), p. 102).
- Prove that $\|P(f_k)\psi - P(f)\psi\|^2 = \int_{\mathbb R} |f_k(\lambda) - f(\lambda)|^2\, d\mu_\psi(\lambda) \to 0$ by [dominated convergence](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the integrands tend to $0$ pointwise and are bounded by the constant $(\sup_j \|f_j\|_\infty + \|f\|_\infty)^2$, which is integrable for the finite measure $\mu_\psi$ (Teschl, 2014, Section 3.1, proof of Theorem 3.1, p. 103).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, Section 3.1, Equation (3.18) and Theorem 3.1, pp. 102–103.
