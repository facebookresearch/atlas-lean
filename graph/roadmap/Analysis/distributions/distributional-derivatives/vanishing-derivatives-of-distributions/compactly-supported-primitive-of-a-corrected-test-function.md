# Compactly supported primitive after subtracting the coordinate integral

Fix an integer $n\ge1$. Write $x=(y,z)\in\mathbb R^{n-1}\times\mathbb R$. Let $\varphi\in C_c^\infty(\mathbb R^n;\mathbb C)$ and choose $\theta\in C_c^\infty(\mathbb R;\mathbb C)$ with $\int_{\mathbb R}\theta(t)\,dt=1$. Set $A(y)=\int_{\mathbb R}\varphi(y,t)\,dt$. Then

$$
h(y,z)=\int_{-\infty}^{z}\bigl(\varphi(y,t)-A(y)\theta(t)\bigr)\,dt
$$

is smooth and compactly supported on $\mathbb R^n$, with $\partial_z h(y,z)=\varphi(y,z)-A(y)\theta(z)$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Complex Distribution](../../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/subanalytic-sheaves-and-tempered-distributions/tempered-distribution-section-models/complex-distribution.md)
- [Mixed Partial](../../spaces-of-test-functions/mixed-partial.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Derivative of an interval integral at the upper endpoint](../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [The continuous image of a compact space is compact](../../../../Topology/compactness/compact-image.md): projection of the support onto the remaining coordinates. Choose $R$ large enough to contain the last-coordinate supports of $\varphi$ and $\theta$ in $[-R,R]$. The primitive is zero below $-R$ and also above $R$, because for each $y$ the corrected integrand has integral $A(y)-A(y)\int\theta=0$. Its support therefore lies in the compact product of the projected support of $\varphi$ with $[-R,R]$.

## Sources

- Michael Kunzinger, [*Theory of Distributions*](https://www.mat.univie.ac.at/~mike/teaching/ss19/distributions.pdf#page=63), University of Vienna, summer term 2019, §4.1, proof of Theorem 4.1.7: the corrected test after (4.1.10), printed p. 57, and its compactly supported primitive and last derivative, p. 58.
