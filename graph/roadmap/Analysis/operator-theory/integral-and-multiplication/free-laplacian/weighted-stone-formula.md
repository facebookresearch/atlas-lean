# Weighted Stone formula for bounded continuous spectral functions

Let $A$ be a self-adjoint operator on a complex [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) $H$ with [spectral resolution](../../spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md) and resolvent $R_A(z) = (A - zI)^{-1}$, and let $f : \mathbb R \to \mathbb C$ be a bounded [continuous](../../../../Topology/topological-spaces/continuous-map.md) function. Then as $\varepsilon \downarrow 0$,

$$\frac{1}{2\pi i} \int_{\mathbb R} f(\lambda)\bigl(R_A(\lambda + i\varepsilon) - R_A(\lambda - i\varepsilon)\bigr)\, d\lambda \longrightarrow f(A)$$

strongly on $H$.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md)
- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-integration-against-a-pvm.md)
- [Continuous map](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-integration-against-a-pvm.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

- Prove that for every bounded continuous function $f : \mathbb R \to \mathbb C$ and every $x \in \mathbb R$, $\lim_{\varepsilon \downarrow 0} \frac{1}{\pi} \int_{\mathbb R} f(\lambda) \frac{\varepsilon}{(x - \lambda)^2 + \varepsilon^2}\, d\lambda = f(x)$ (stated without proof in Teschl, 2014, Section 4.1, Problem 4.3, p. 135).
- Prove that for every $\varepsilon > 0$ and every $x \in \mathbb R$, $\bigl|\frac{1}{\pi} \int_{\mathbb R} f(\lambda) \frac{\varepsilon}{(x - \lambda)^2 + \varepsilon^2}\, d\lambda\bigr| \le \|f\|_\infty$ (not covered in Teschl, 2014, Section 4.1, Problem 4.3, p. 135).
- Prove that for $f_\varepsilon(x) = \frac{1}{2\pi i} \int_{\mathbb R} f(\lambda)\bigl((x - \lambda - i\varepsilon)^{-1} - (x - \lambda + i\varepsilon)^{-1}\bigr)\, d\lambda$, $f_\varepsilon(A) = \frac{1}{2\pi i} \int_{\mathbb R} f(\lambda)(R_A(\lambda + i\varepsilon) - R_A(\lambda - i\varepsilon))\, d\lambda$ (not covered in Teschl, 2014, Section 4.1, Problem 4.3, p. 135).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, Section 4.1, Problem 4.3, p. 135.
