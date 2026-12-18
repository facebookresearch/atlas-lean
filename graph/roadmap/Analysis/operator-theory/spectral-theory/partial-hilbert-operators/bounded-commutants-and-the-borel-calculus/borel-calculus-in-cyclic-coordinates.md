# Borel spectral calculus in cyclic coordinates

Let $A$ be a possibly unbounded self-adjoint operator on a nonzero separable complex Hilbert space $H$, with spectral measure $P_A$. Suppose $v\in H$ is cyclic: the vectors $g(A)v$ for bounded complex Borel $g$ have dense span in $H$. Let $\mu_v$ be the finite Borel measure given by $\mu_v(E)=\|P_A(E)v\|^2$ for Borel $E$. Let $U_v:H\to L^2(\mathbb R,\mu_v;\mathbb C)$ be the unique unitary satisfying $U_v(g(A)v)=[g]$ for every bounded complex Borel $g$, where $[g]$ denotes the class of $g$ modulo $\mu_v$-almost-everywhere equality. For a complex Borel function $f$ on $\mathbb R$, let $M_f$ be multiplication by $f$ on the domain $D(M_f)=\{g\in L^2(\mathbb R,\mu_v;\mathbb C):fg\in L^2(\mathbb R,\mu_v;\mathbb C)\}$, with products taken modulo $\mu_v$-almost-everywhere equality. Then the spectral-calculus operator $f(A)$ satisfies

$$
U_v\bigl(D(f(A))\bigr)=D(M_f),\qquad U_v(f(A)u)=M_f(U_vu)\quad\text{for every }u\in D(f(A)).
$$

In particular, taking $f(\lambda)=\lambda$ identifies $A$ with coordinate multiplication on exactly the classes $g$ for which $\int_{\mathbb R}\lambda^2|g(\lambda)|^2\,d\mu_v(\lambda)<\infty$.

## Depends on

- [Unitary scalar coordinates of a cyclic subspace](unitary-cyclic-spectral-coordinates.md)
- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

None.

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, 2nd ed., American Mathematical Society, Graduate Studies in Mathematics 157 (2014), ISBN 978-1-4704-1704-8, §3.1, (3.36)–(3.38), pp. 105–106, and Theorem 3.6, p. 109; §4.2, proof of Theorem 4.8, p. 137.
