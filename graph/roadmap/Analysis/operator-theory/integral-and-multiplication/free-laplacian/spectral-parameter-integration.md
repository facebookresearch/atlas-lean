# Parameter integration in the spectral functional calculus

Let $A$ be a self-adjoint operator on a complex [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) $H$ with [spectral resolution](../../spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md) and spectrum $\sigma(A) \subseteq \mathbb R$, let $I = [t_0, t_1] \subset \mathbb R$ be a [compact](../../../../Topology/compactness/compact-subsets/compact-subset.md) interval, and let $f : I \times \sigma(A) \to \mathbb C$ be a bounded [measurable](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) function such that $t \mapsto f(t, \lambda)$ is [continuous](../../../../Topology/topological-spaces/continuous-map.md) on $I$ for every $\lambda \in \sigma(A)$. Put $F(\lambda) = \int_I f(t, \lambda)\, dt$. Then for every $\psi \in H$, $t \mapsto f(t, A)\psi$ is continuous into $H$, and its [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md) equals $F(A)\psi$:

$$F(A)\psi = \int_I f(t, A)\psi\, dt \quad (\psi \in H).$$

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md)
- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-integration-against-a-pvm.md)
- [Compact subset of a topological space](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Continuous map](../../../../Topology/topological-spaces/continuous-map.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-integration-against-a-pvm.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md)

## Expansion

- Prove that for every $\psi \in H$ and $t \in I$, $\lim_{s \to t} \|(f(s, A) - f(t, A))\psi\|^2 = \lim_{s \to t} \int_{\sigma(A)} |f(s, \lambda) - f(t, \lambda)|^2\, d\mu_\psi(\lambda) = 0$ (Teschl, 2014, Section 3.1, Theorem 3.1, Equation (3.18), pp. 102–103).
- Prove that for every $\phi, \psi \in H$, $\langle \phi, \int_I f(t, A)\psi\, dt \rangle = \int_I \int_{\sigma(A)} f(t, \lambda)\, d\mu_{\phi, \psi}(\lambda)\, dt = \int_{\sigma(A)} F(\lambda)\, d\mu_{\phi, \psi}(\lambda)$ (Teschl, 2014, Section 4.1, proof of Lemma 4.1, Equation (4.16), p. 134).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, Section 4.1, Lemma 4.1, Equations (4.12) and (4.16), pp. 133–134, and Section 3.1, Theorem 3.1, Equation (3.18), pp. 102–103.
