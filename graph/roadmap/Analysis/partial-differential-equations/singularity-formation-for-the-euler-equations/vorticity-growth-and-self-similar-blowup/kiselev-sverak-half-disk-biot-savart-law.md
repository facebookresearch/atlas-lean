# Odd-symmetric half-disk Biot–Savart law

Fix an odd-symmetric disk Euler solution in the [disk setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md). For $y\ne e_2$ and $x\in D^\circ$, put

$$
\bar y=e_2+\frac{y-e_2}{|y-e_2|^2},\qquad
\tilde x=(-x_1,x_2).
$$

Away from its singular points, the Green function of the Laplacian on $D$ with zero boundary values, in the source's sign ($\psi=\int_D G_D(\cdot,y)f(y)\,dy$ solves $\Delta\psi=f$ in $D^\circ$ with $\psi=0$ on $\partial D$; it is the negative of the [Dirichlet Green's function](../../../potential-theory/green-s-identities-and-green-s-functions/dirichlet-green-function.md), which is built from the kernel of $-\Delta$), is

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
- [Dirichlet Green's function from a harmonic correction](../../../potential-theory/green-s-identities-and-green-s-functions/dirichlet-green-function.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Green's function and Poisson kernel of a ball](../../../potential-theory/green-s-identities-and-green-s-functions/green-and-poisson-kernels-of-a-ball.md)
- [Free-space fundamental solution of the negative Laplacian](../../../potential-theory/green-s-identities-and-green-s-functions/free-space-fundamental-solution.md)
- [Schauder estimates and classical Dirichlet solvability](../../elliptic-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/schauder-interior-and-boundary-estimates.md)
- [Recovery from Dirichlet data and the Laplacian](../../../potential-theory/green-s-identities-and-green-s-functions/dirichlet-green-representation.md)
- [Green's first identity](../../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md)
- [Divergence theorem for fields continuously differentiable up to the boundary](../../../potential-theory/green-s-identities-and-green-s-functions/divergence-theorem-up-to-the-boundary.md)
- [Hölder's inequality for nonnegative functions](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Gronwall inequality in integral form](../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)

## Sources

- A. Kiselev and V. Šverák, *Small scale creation for solutions of the incompressible two-dimensional Euler equation*, Ann. of Math. (2) 180(3) (2014), 1205–1220, Section 3, displayed half-disk Biot–Savart representation, [DOI:10.4007/annals.2014.180.3.9](https://doi.org/10.4007/annals.2014.180.3.9).
- Read in the published version (*Annals of Mathematics* 180 (2014), 1205–1220, the journal's PDF); step locators are its printed pages.
