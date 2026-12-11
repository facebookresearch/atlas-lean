# Separated harmonic modes bounded at the center of the disc

Let $u(r,\theta)=R(r)\Theta(\theta)$ be a nonzero real separated solution of Laplace’s equation on $0<r<1$, with $2\pi$-periodic angular factor and bounded at the center. With separation constant $\lambda$ the equations for the two factors are

$$\Theta''+\lambda\Theta=0,\qquad r^2R''+rR'-\lambda R=0.$$

Periodicity selects $\lambda=n^2$ for integers $n\ge0$. For $n=0$ the angular factor is constant and the radial solutions are $A+B\log r$. For $n\ge1$ the angular solutions are the linear combinations of $\cos(n\theta)$ and $\sin(n\theta)$, and the radial solutions are $Ar^n+Br^{-n}$. Boundedness as $r\downarrow0$ forces $B=0$ in each case. Thus the bounded separated modes are constants and functions of the form

$$r^n\bigl(a\cos(n\theta)+b\sin(n\theta)\bigr),\qquad n\ge1.$$

## Depends on

- [Dirichlet boundary data in polar coordinates on the unit disc](boundary-data-in-polar-coordinates.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): primes are ordinary derivatives of the radial or angular factor in its own variable.

## Proof depends on

- [The planar Laplacian in polar coordinates](planar-laplacian-in-polar-coordinates.md): substitution of a product separates the radial and angular equations.

## Expansion

Attach the periodic angular eigenvalue calculation of Lebl, §4.1, Example 4.1.5, p. 192, and the general radial Euler-equation solutions used in §4.10.2, pp. 265–266.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §4.10.2, pp. 265–266 (separation, periodic angular factors and exclusion of the singular radial factors); §4.1, Example 4.1.5, p. 192 (periodic endpoint conditions).
