# Balancing opposite-edge fluxes of a harmonic function

Let $R=(0,a)\times(0,b)$, with $a,b>0$, and let $u$ be real and $C^2$ on a neighborhood of $\overline R$, harmonic on $R$. Write $\phi(y)=u_x(0,y)$, $\psi(y)=u_x(a,y)$, $g(x)=u_y(x,0)$, and $h(x)=u_y(x,b)$. These are derivatives in increasing coordinate directions, **not** four outward derivatives. The signed fluxes of the two pairs of sides satisfy

$$X=\int_0^b(\psi-\phi)\,dy,\qquad Y=\int_0^a(h-g)\,dx,\qquad X+Y=0.$$

The pairs need not balance separately. Subtracting a multiple of $x^2-y^2$ gives a harmonic function for which both pair fluxes vanish. Equivalently, compatible edge data can be reduced to separately balanced data by subtracting the coordinate-derivative traces of this harmonic correction. This reduction is not an existence theorem for the Neumann problem.

## Depends on

- [Is Harmonic On](../../not-yet-classified/amr22-problem3027/is-harmonic-on.md)
- [Continuous derivatives up to the boundary](../green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md): the side values are classical traces; the neighborhood hypothesis supplies the required regularity up to all four edges.

## Proof depends on

- [Green's theorem](../../real-functions/multivariable-calculus/greens-theorem.md): for the classical rectangle considered here, Green’s theorem gives the total-flux identity (6.2.37).
- [Linear combinations of harmonic functions are harmonic](laplacian-linear-combination-eq-zero.md): subtracting a scalar multiple of Ivrii’s harmonic polynomial preserves harmonicity. Its two opposite-side flux imbalances are nonzero and cancel, so one scalar can remove both imbalances of compatible data.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=228), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.2.4, Remark 6.2.3(b)–(c), (6.2.37)–(6.2.38), p. 218, after the rectangle setup (6.2.30)–(6.2.33), p. 217. The remark proposes the harmonic polynomial to reduce one compatibility equation to the two separate ones; Ivrii does not give the coefficient explicitly. Its evaluation from the side derivatives in the PR description is independent.
