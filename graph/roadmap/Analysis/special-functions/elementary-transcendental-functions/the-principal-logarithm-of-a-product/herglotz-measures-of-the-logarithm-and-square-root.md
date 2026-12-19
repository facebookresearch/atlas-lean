# Herglotz measures of the principal logarithm and square root

On $\Omega=\mathbb C\setminus(-\infty,0]$ take the principal branches. Write $K(t,z)=(t-z)^{-1}-t/(1+t^2)$ for the regularized Cauchy kernel. Then

$$
\operatorname{Log}z=\int_{-\infty}^0 K(t,z)\,dt,\qquad
\sqrt z=\frac1{\sqrt2}+\frac1\pi\int_{-\infty}^0 K(t,z)\sqrt{-t}\,dt.
$$

These are Herglotz representations with no linear drift. Their representing measures are supported on the nonpositive ray, with Lebesgue densities $1$ and $\sqrt{-t}/\pi$ on the negative axis, respectively; neither measure has an atom at zero. The integrals converge absolutely with the subtraction inside the kernel.

## Depends on

- [Principal logarithm](principal-logarithm.md): on the slit plane the argument lies strictly between $-\pi$ and $\pi$.
- [Principal value of a complex power](principal-value-of-a-complex-power.md): the square root is $\exp(\operatorname{Log}(z)/2)$.
- [Real-line representing data of a Herglotz–Nevanlinna function](../../../complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/imaginary-axis-growth-and-representing-measures/representing-data-on-the-real-line.md): the displays, restricted to the upper half-plane, are such data with $b=0$, with $a=0$ and $a=1/\sqrt2$ respectively, and with the stated densities.

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../principal-logarithm-holomorphic.md)
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Change of variables in the Lebesgue integral on the line](../../../real-functions/integration/change-of-variables-on-an-interval.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), AMS Graduate Studies in Mathematics 157 (2014), §3.4: representation convention (3.94)–(3.97), p. 121, and principal branches, p. 120. The main result is derived here.
