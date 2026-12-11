# Compactly supported primitive after subtracting the coordinate integral

Write $x=(y,z)\in\mathbb R^{n-1}\times\mathbb R$, with $n\ge1$. Given $\varphi\in C_c^\infty(\mathbb R^n;\mathbb C)$ and $\theta\in C_c^\infty(\mathbb R;\mathbb R)$ with $\int_{\mathbb R}\theta(s)\,ds=1$, put $A(y)=\int_{\mathbb R}\varphi(y,s)\,ds$. The function

$$
 h(y,z)=\int_{-\infty}^{z}\bigl(\varphi(y,s)-A(y)\theta(s)\bigr)\,ds
$$

belongs to $C_c^\infty(\mathbb R^n;\mathbb C)$ and satisfies $\partial_z h(y,z)=\varphi(y,z)-A(y)\theta(z)$. For $n=1$ there is no $y$ variable.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Test function on an open set](../../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): the real and imaginary parts of a complex test are smooth and compactly supported.
- [Mixed Partial](../../spaces-of-test-functions/mixed-partial.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Derivative of an interval integral at the upper endpoint](../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): start the integral at any fixed point below the supports in the last coordinate.
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): differentiation in the other coordinates takes place under an integral over a fixed bounded interval.
- [The continuous image of a compact space is compact](../../../../Topology/compactness/compact-image.md): the projection of the support of the test to the remaining coordinates is compact.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): the primitive vanishes outside a bounded cylinder, including above the supports because the corrected integrand has integral zero on each line.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part I](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=744), UC San Diego lecture notes, June 9, 2003, §34.2, construction in the proof of Lemma 34.15, pp. 730–731 (the corrected test, its primitive, and the displayed coordinate derivative on p. 731).
