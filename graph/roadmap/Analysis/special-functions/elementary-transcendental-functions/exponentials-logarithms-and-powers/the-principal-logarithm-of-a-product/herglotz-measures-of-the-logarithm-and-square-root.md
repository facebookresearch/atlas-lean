# The Herglotz representing measure of the principal square root

On $\Omega=\mathbb C\setminus(-\infty,0]$ take the principal square root. Write $K(t,z)=(t-z)^{-1}-t/(1+t^2)$ for the regularized Cauchy kernel. Then

$$
\sqrt z=\frac1{\sqrt2}+\frac1\pi\int_{-\infty}^0 K(t,z)\sqrt{-t}\,dt.
$$

This Herglotz representation has no linear drift. Its measure is supported on the nonpositive real axis, with density $\sqrt{-t}/\pi$ for $t<0$ and no atom at zero. The integral converges absolutely with the subtraction inside the kernel.

## Depends on

- [Principal logarithm](principal-logarithm.md): on the slit plane the argument lies strictly between $-\pi$ and $\pi$.
- [Principal value of a complex power](principal-value-of-a-complex-power.md): the square root is $\exp(\operatorname{Log}(z)/2)$.
- [Real-line representing data of a Herglotz–Nevanlinna function](../../../../complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/imaginary-axis-growth-and-representing-measures/representing-data-on-the-real-line.md): the square-root formula on the upper half-plane has $a=1/\sqrt2$, $b=0$ and the indicated density.

## Proof depends on

- [Negative-axis measure of the principal square root](../../../../complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/negative-axis-measure-of-the-principal-square-root.md): the integral identity, with the integrability of $\sqrt{-t}/(1+t^2)$ on $(-\infty,0)$.
- [Herglotz–Nevanlinna functions on the upper half-plane](../../../../complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/imaginary-axis-growth-and-representing-measures/herglotz-nevanlinna-functions.md): the class to which the square root on the upper half-plane belongs.
- [Interval inversion and unique representing data](../../../../complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/boundary-recovery-of-herglotz-measures/interval-inversion-and-unique-representing-data.md): the representing measure and constants are unique.
- [Two half-plane maps from the principal square root](../../../../complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/complex-boundary-values-of-half-plane-self-maps/two-half-plane-maps-from-the-principal-square-root.md): holomorphy and positivity of the imaginary part of the square root on the upper half-plane.
- [Differentiating a Herglotz integral off its support](../../../../complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/differentiating-a-herglotz-integral-off-its-support.md): local domination of the compensated kernel off the support.

## Related topics

- [Negative-axis representation of the principal logarithm](../../../../complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/negative-axis-representation-of-the-principal-logarithm.md) gives the representation for the logarithm.

## Expansion

- Check the representation and the normalization of the density against Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.4, the example after Theorem 3.20, p. 122, and Theorem 3.23, (3.104)–(3.105), p. 123.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), AMS Graduate Studies in Mathematics 157 (2014), §3.4: representation convention (3.94)–(3.97), p. 121, and principal branches, p. 120. The example after Theorem 3.20, p. 122, gives the two integral representations. In the square-root example the printed density lacks the factor $1/\pi$: Theorem 3.23, (3.104)–(3.105), p. 123, gives the unique representing data, with density $\sqrt{-\lambda}/\pi$ on the negative half-line.
