# Solvability determines the first eigenvalue coefficient

Let $(A_k,\lambda_k,x_k)$ be the Taylor data of a simple nonzero eigenpair for a compact self-adjoint operator family, and let $I$ be the identity on $H$. Let $s$ be a candidate first eigenvalue coefficient. The equation $(A_0-\lambda_0 I)y=sx_0-A_1x_0$ is solvable precisely when $\langle x_0,sx_0-A_1x_0\rangle=0$. For the eigenpair branch, $y=x_1$ solves this equation with $s=\lambda_1$, so

$$
\lambda'(0)=\frac{\langle x_0,A_1 x_0\rangle}{\|x_0\|^2}.
$$

The inner product is linear in its second argument. The denominator is retained because $x_0$ need not be a unit vector.

## Depends on

- [Taylor data for a simple eigenpair](taylor-data-for-a-simple-eigenpair.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)

## Proof depends on

- [Linear equation for the eigenvector derivative](linear-equation-for-the-eigenvector-derivative.md)
- [Riesz–Schauder theorem on a Hilbert space, adjoint form](../../../compact-and-fredholm/riesz-schauder-theory/range-eq-orthogonal-ker-smul-one-sub-adj.md): here $\lambda_0$ is real and nonzero, $A_0^*=A_0$, and the kernel is $\mathbb C x_0$; multiplying the shifted operator by $-1$ does not change its range.
- [A self-adjoint element of a unital C*-algebra has real spectrum](../../../../operator-algebras/banach-algebras-and-functional-calculus/spectra-of-elements-in-c-algebras/cstar-hermitian-real-spectrum.md): apply this to $A_0$ as a bounded operator on $H$, so the conjugate spectral parameter in the adjoint-form criterion is $\lambda_0$.

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis*, Chapter 9, World Scientific, §9.6, pp. 235–236, Theorem 9.26 and the solvability condition and quotient after (9.31) (not read; unverified).

## Related topics

- [Degenerate first-order Rayleigh–Schrödinger perturbation theory](../../../../../Physics/atomic-and-quantum-physics/atomic-perturbation-and-zeeman-stark/degenerate-first-order-perturbation-theory.md)
- [Caswell's sensitivity formula](../../../../../Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/eigenvalue-sensitivity.md): for a simple real matrix eigenvalue, the entry derivatives use a left and a right eigenvector, rather than the self-adjoint Hilbert-space solvability condition here.
