# Compactly supported primitive after subtracting the coordinate integral

Write $x=(y,z)\in\mathbb R^{n-1}\times\mathbb R$. Let $\varphi\in C_c^\infty(\mathbb R^n;\mathbb C)$ and choose $\theta\in C_c^\infty(\mathbb R;\mathbb C)$ with $\int_{\mathbb R}\theta(t)\,dt=1$. Set $A(y)=\int_{\mathbb R}\varphi(y,t)\,dt$. Then

$$
h(y,z)=\int_{-\infty}^{z}\bigl(\varphi(y,t)-A(y)\theta(t)\bigr)\,dt
$$

is smooth and compactly supported on $\mathbb R^n$, with $\partial_z h(y,z)=\varphi(y,z)-A(y)\theta(z)$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Test function on an open set](../../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): the real and imaginary parts of a test function.
- [Mixed Partial](../../spaces-of-test-functions/mixed-partial.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Derivative of an interval integral at the upper endpoint](../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [The continuous image of a compact space is compact](../../../../Topology/compactness/compact-image.md): projection of the support onto the remaining coordinates.

## Sources

- Michael Kunzinger, [*Theory of Distributions*](https://www.mat.univie.ac.at/~mike/teaching/ss19/distributions.pdf#page=63), University of Vienna, summer term 2019, §4.1, proof of Theorem 4.1.7: the corrected test after (4.1.10), printed p. 57, and its compactly supported primitive and last derivative, p. 58.
