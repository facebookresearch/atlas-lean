# Polynomial embedding of the restricted three-body vector field by appended differential equations

For the planar circular restricted three-body problem, making the reciprocal distances to the primaries new unknowns that solve their own differential equations, with scalar initial constraints tying them to the positions, turns the vector field into a quintic polynomial one in six variables whose constrained periodic solutions correspond to the periodic solutions of the original system.

**Statement (Lessard–Mireles James–Ransford 2016, Section 2 and Section 2.1; Eqs. (2.1)–(2.5) as numbered in the author manuscript).** Let $\mu \in (0, 1)$, with a primary of mass $1 - \mu$ at $(-\mu, 0)$ and one of mass $\mu$ at $(1 - \mu, 0)$ in the rotating frame. Put

$$
r_1(x, y) := \sqrt{(x + \mu)^2 + y^2}, \qquad r_2(x, y) := \sqrt{(x - 1 + \mu)^2 + y^2}, \qquad V(x, y) := \frac{x^2 + y^2}{2} + \frac{1 - \mu}{r_1} + \frac{\mu}{r_2},
$$

and consider the rotating equations $x'' = 2y' + \partial_x V$, $y'' = -2x' + \partial_y V$, written as a first-order system in $(x_1, x_2, x_3, x_4) = (x, x', y, y')$. Along a solution that avoids both primaries ($r_1, r_2 > 0$), the variables $x_5 := 1 / r_1(x_1, x_3)$ and $x_6 := 1 / r_2(x_1, x_3)$ make $(x_1, \dots, x_6)$ a solution of the quintic polynomial system

$$
\begin{aligned}
x_1' &= x_2, & x_2' &= 2x_4 + x_1 - (1 - \mu)(x_1 + \mu) x_5^3 - \mu (x_1 - 1 + \mu) x_6^3, \\
x_3' &= x_4, & x_4' &= -2x_2 + x_3 - (1 - \mu) x_3 x_5^3 - \mu x_3 x_6^3, \\
x_5' &= -x_5^3 \big( (x_1 + \mu) x_2 + x_3 x_4 \big), & x_6' &= -x_6^3 \big( (x_1 - 1 + \mu) x_2 + x_3 x_4 \big),
\end{aligned}
$$

subject to the scalar constraints

$$
x_5(0) = \frac{1}{\sqrt{(x_1(0) + \mu)^2 + x_3(0)^2}}, \qquad x_6(0) = \frac{1}{\sqrt{(x_1(0) - 1 + \mu)^2 + x_3(0)^2}} .
$$

Periodic solutions of the three-body system that avoid the primaries correspond to periodic solutions of the quintic system that satisfy these two constraints.

## Depends on

- [Effective potential of the restricted three-body problem](../../../Physics/classical-mechanics/gravitation-and-orbits/restricted-three-body-problem-and-thrust-only-re/effective-potential.md)
- [Off the primaries, Newton's law gives the rotating equations](../../../Physics/classical-mechanics/gravitation-and-orbits/restricted-three-body-problem-and-thrust-only-re/rotating-equations.md)

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md)

## Remarks

The source's claims beyond the statement above. The authors state that the device extends to further elementary functions by appending suitable differential equations, and they treat it as the Fourier-series analogue of automatic differentiation for power series; the enlarged system is polynomial when, as in the example above, the appended equations are polynomial in the enlarged set of unknowns. For a Fourier series $f(z) = \sum_n a_n e^{inz}$, the coefficients $b_n$ of $e^{f}$ satisfy the convolution equations $i n b_n = \sum_{k} i k \, b_{n-k} a_k$ for $n \in \mathbb{Z}$ together with the constraint $\sum_n b_n = e^{\sum_n a_n}$ (Lessard–Mireles James–Ransford 2016, Section 1.5 of the published version; Section 1.2 and Eqs. (1.14)–(1.15) of the author manuscript).

## Sources

- J.-P. Lessard, J. D. Mireles James, and J. Ransford, *Automatic differentiation for Fourier series and the radii polynomial approach*, Physica D 334 (2016), 174–186, Section 1.5 (automatic differentiation for Fourier series; Section 1.2 and Eqs. (1.14)–(1.15) of the author manuscript), Section 2 and Section 2.1 (Eqs. (2.1)–(2.5) of the author manuscript), [DOI:10.1016/j.physd.2016.02.007](https://doi.org/10.1016/j.physd.2016.02.007).
