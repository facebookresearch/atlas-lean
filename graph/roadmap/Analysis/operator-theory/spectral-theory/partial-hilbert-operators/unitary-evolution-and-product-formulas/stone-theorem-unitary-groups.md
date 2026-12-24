# Stone's theorem on one-parameter unitary groups

Let $U$ be a strongly continuous one-parameter unitary group on a separable complex Hilbert space $H$, with generator $A$ in the Hamiltonian sign convention. Then $A$ is densely defined and self-adjoint, and $U(t)=e^{-itA}$ for every $t\in\mathbb{R}$.

Here $U(0)=I$, $U(s+t)=U(s)U(t)$ for real $s,t$, each $U(t)$ is unitary, and each orbit $t\mapsto U(t)x$ is norm-continuous. The generator is the operator

$$
D(A)=\left\{x\in H:\lim_{h\to0}\frac{U(h)x-x}{h}\text{ exists in }H\right\},\qquad Ax=i\lim_{h\to0}\frac{U(h)x-x}{h},
$$

and $e^{-itA}$ is defined by the spectral calculus of the self-adjoint operator $A$. Together with the converse direction, in which $t\mapsto e^{-itA}$ is a strongly continuous one-parameter unitary group whose generator is $A$ for every self-adjoint $A$, this gives a bijection

$$
A\longmapsto\bigl(t\mapsto e^{-itA}\bigr)
$$

from the self-adjoint operators on $H$ onto the strongly continuous one-parameter unitary groups on $H$, whose inverse sends a group to its generator. The case $H=\{0\}$ is included.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Strongly Continuous Unitary Representation](../../../../operator-algebras/c-star-dynamical-systems/covariant-representation/strongly-continuous-unitary-representati.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Infinitesimal generator of a one-parameter unitary group](generator-of-a-one-parameter-unitary-group.md)
- [The unitary exponential of a self-adjoint operator](unitary-exponential-and-its-domain.md)

## Proof depends on

- [The unitary exponential of a self-adjoint operator](unitary-exponential-and-its-domain.md)
- [Invariant dense subspaces are cores for a unitary group generator](invariant-dense-subspace-is-a-generator-core.md)
- [Uniqueness for the abstract Schrödinger initial value problem](unique-solution-of-the-abstract-schrodinger-equation.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the smoothed vectors $\int_{\mathbb{R}}\varphi(t)U(t)x\,dt$, $\varphi\in C_c^\infty(\mathbb{R})$, that form a dense invariant subspace of $D(A)$.

## Related topics

- [Time evolution by a Hermitian Hamiltonian is unitary](../../../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md) — the finite-dimensional case.

## Sources

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, Graduate Studies in Mathematics 99, American Mathematical Society, 2009 (online author's copy), §5.1, Theorems 5.1 and 5.2, pp. 123–124 (also 2nd ed., Graduate Studies in Mathematics 157, 2014, §5.1, Theorems 5.1 and 5.3, pp. 145–147 (not read; unverified)).
- Michael Reed and Barry Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised and enlarged ed., Academic Press, 1980, §VIII.4, Theorem VIII.8 (stated with the opposite sign convention $U(t)=e^{itA}$) (not read; unverified).
- Brian C. Hall, *Quantum Theory for Mathematicians*, Graduate Texts in Mathematics 267, Springer, 2013, Chapter 10 (not read; unverified).
- Roger Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §22.4 (not read; unverified).
