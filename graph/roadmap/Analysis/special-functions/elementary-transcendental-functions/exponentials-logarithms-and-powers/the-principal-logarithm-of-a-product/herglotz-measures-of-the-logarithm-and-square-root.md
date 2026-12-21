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
- [Real-line representing data of a Herglotz–Nevanlinna function](../../../../complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/imaginary-axis-growth-and-representing-measures/representing-data-on-the-real-line.md): the displays, restricted to the upper half-plane, are such data with $b=0$, with $a=0$ and $a=1/\sqrt2$ respectively, and with the stated densities.

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../principal-logarithm-holomorphic.md)
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Change of variables in the Lebesgue integral on the line](../../../../real-functions/integration/change-of-variables-on-an-interval.md)

## Expansion

A good expansion links:

- the bound $|K(t,z)|\le C_Q/(1+t^2)$ for $t\le0$ and $z$ in a compact subset $Q$ of $\Omega$;
- the antiderivative $\tfrac12\log(1+s^2)-\operatorname{Log}(s+z)$ of $K(-s,z)$ on $[0,\infty)$, from [the derivative of the principal logarithm](../principal-logarithm-holomorphic.md);
- the integrals $\int_0^\infty du/(u^2+w^2)=\pi/(2w)$ for $\operatorname{Re}w>0$, and $\int_0^\infty du/(1+u^4)=\pi/(2\sqrt2)$;
- the substitution $s=u^2$ by [change of variables in the Lebesgue integral on the line](../../../../real-functions/integration/change-of-variables-on-an-interval.md);
- uniqueness of the representing data of a Herglotz–Nevanlinna function, through the limit of $\frac1\pi\int_\alpha^\gamma\operatorname{Im}F(x+i\varepsilon)\,dx$ as $\varepsilon\downarrow0$;
- [Dynkin's π–λ theorem](../../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md), for measures agreeing on bounded open intervals.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), AMS Graduate Studies in Mathematics 157 (2014), §3.4: representation convention (3.94)–(3.97), p. 121, and principal branches, p. 120. The example after Theorem 3.20, p. 122, gives the two integral representations. In the square-root example the printed density lacks the factor $1/\pi$: Theorem 3.23, (3.104)–(3.105), p. 123, gives the unique representing data, with density $\sqrt{-\lambda}/\pi$ on the negative half-line.
