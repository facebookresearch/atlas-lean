# Odd-symmetric half-disk Biot–Savart law

**Lemma.** Fix an odd-symmetric disk Euler solution in the [disk setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md). Thus $D=\{x:|x-e_2|\le 1\}$, $e_2=(0,1)$, $D^+=D\cap\{x_1\ge 0\}$, and $\omega$ is odd in $x_1$. For $y\ne e_2$ and $x\in D^\circ$, put

$$
\bar y=e_2+\frac{y-e_2}{|y-e_2|^2},\qquad
\tilde x=(-x_1,x_2).
$$

Away from its singular points, the Dirichlet Green kernel on $D$ is

$$
G_D(x,y)=\frac{1}{2\pi}
\bigl(\log|x-y|-\log|x-\bar y|-\log|y-e_2|\bigr).
$$

For $t\ge 0$, the velocity has the following representation, where $\nabla^\perp = (\partial_{x_2}, -\partial_{x_1})$:

$$
u(x,t)=\nabla^\perp\int_D G_D(x,y)\omega(y,t)\,dy
=\frac{1}{2\pi}\nabla^\perp
\int_{D^+}
\log\left(
\frac{|x-y|\,|\tilde x-\bar y|}
{|x-\bar y|\,|\tilde x-y|}
\right)\omega(y,t)\,dy.
$$

## Depends on

- [Odd-symmetric disk Euler setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md)
- [Yudovich global well-posedness and double-exponential bound for 2D Euler](yudovich-global-well-posedness-for-2d-euler.md)
- [Vorticity](../vorticity.md)
- [The vorticity equation of an ideal incompressible fluid](../../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)
- [Biot–Savart law recovering velocity from vorticity](../../../../Physics/fluid-mechanics/rotational-fluid-motion/biot-savart-velocity-from-vorticity.md)
- [Dirichlet Green's function from a harmonic correction](../../../potential-theory/green-s-identities-and-green-s-functions/dirichlet-green-function.md)
- [Green's function and Poisson kernel of a ball](../../../potential-theory/green-s-identities-and-green-s-functions/green-and-poisson-kernels-of-a-ball.md)

## Proof depends on

- [Biot–Savart law recovering velocity from vorticity](../../../../Physics/fluid-mechanics/rotational-fluid-motion/biot-savart-velocity-from-vorticity.md)
- [Dirichlet Green's function from a harmonic correction](../../../potential-theory/green-s-identities-and-green-s-functions/dirichlet-green-function.md)
- [Green's function and Poisson kernel of a ball](../../../potential-theory/green-s-identities-and-green-s-functions/green-and-poisson-kernels-of-a-ball.md)
- Kiselev–Šverák, Section 3, explicit Dirichlet Green function and odd-symmetry reduction to the half disk.

## Expansion

Establish the Green-kernel representation, treatment of the inversion point $y=e_2$ and logarithmic singularities, and differentiation of the integral. Put the preservation of odd symmetry under Euler evolution, asserted in the opening of Section 3, on a separate result page; the setup definition assumes the odd-symmetric class and does not prove its invariance.

## Sources

- A. Kiselev and V. Šverák, *Small scale creation for solutions of the incompressible two-dimensional Euler equation*, Ann. of Math. (2) 180(3) (2014), 1205–1220, Section 3, displayed half-disk Biot–Savart representation, [DOI:10.4007/annals.2014.180.3.9](https://doi.org/10.4007/annals.2014.180.3.9).
