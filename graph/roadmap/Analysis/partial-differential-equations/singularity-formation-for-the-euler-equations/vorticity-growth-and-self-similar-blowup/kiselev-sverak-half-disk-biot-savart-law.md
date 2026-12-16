# Odd-symmetric half-disk Biot–Savart law

Fix an odd-symmetric disk Euler solution in the [disk setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md). For $y\ne e_2$ and $x\in D^\circ$, put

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

## Proof depends on

- [Green's function and Poisson kernel of a ball](../../../potential-theory/green-s-identities-and-green-s-functions/green-and-poisson-kernels-of-a-ball.md)

## Expansion

- Prove that for a smooth solution of the two-dimensional incompressible Euler equations on $D$ with impermeable boundary condition $u \cdot n = 0$ on $\partial D$, the velocity is given by $u(x, t) = \nabla^\perp \int_D G_D(x, y)\omega(y, t)\,dy$ (stated without proof in Kiselev and Šverák, 2014, Section 1).
- Prove that the two-dimensional incompressible Euler evolution on $D$ preserves odd symmetry $\omega(-x_1, x_2, t) = -\omega(x_1, x_2, t)$ for all $t \ge 0$ (stated without proof in Kiselev and Šverák, 2014, Section 3).

## Sources

- A. Kiselev and V. Šverák, *Small scale creation for solutions of the incompressible two-dimensional Euler equation*, Ann. of Math. (2) 180(3) (2014), 1205–1220, Section 3, displayed half-disk Biot–Savart representation, [DOI:10.4007/annals.2014.180.3.9](https://doi.org/10.4007/annals.2014.180.3.9).
