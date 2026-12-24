# Separated harmonic modes bounded at the center of the disc

Let $u(r,\theta)=R(r)\Theta(\theta)$ be a nonzero real separated solution of Laplace’s equation on $0<r<1$, with $2\pi$-periodic angular factor and bounded at the center. With separation constant $\lambda$ the equations for the two factors are

$$\Theta''+\lambda\Theta=0,\qquad r^2R''+rR'-\lambda R=0.$$

Periodicity selects $\lambda=n^2$ for integers $n\ge0$. For $n=0$ the angular factor is constant and the radial solutions are $A+B\log r$. For $n\ge1$ the angular solutions are the linear combinations of $\cos(n\theta)$ and $\sin(n\theta)$, and the radial solutions are $Ar^n+Br^{-n}$. Boundedness as $r\downarrow0$ forces $B=0$ in each case. Thus the bounded separated modes are constants and functions of the form

$$r^n\bigl(a\cos(n\theta)+b\sin(n\theta)\bigr),\qquad n\ge1.$$

## Depends on

- [Dirichlet boundary data in polar coordinates on the unit disc](boundary-data-in-polar-coordinates.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): primes are ordinary derivatives of the radial or angular factor in its own variable.

## Proof depends on

- [The planar Laplacian in polar coordinates](planar-laplacian-in-polar-coordinates.md): substitution of a product separates the radial and angular equations.

## Expansion

- Prove that for $\lambda<0$ the equation $\Theta''+\lambda\Theta=0$ has no nonzero solution with $\Theta(-\pi)=\Theta(\pi)$ and $\Theta'(-\pi)=\Theta'(\pi)$ (stated without proof in Lebl, 2026, Example 4.1.5, p. 192).
- Prove that the solutions of $\Theta''=0$ with $\Theta(-\pi)=\Theta(\pi)$ are the constant functions (Lebl, 2026, Example 4.1.5, p. 192).
- Prove that for $\lambda>0$, a solution $\Theta(\theta)=A\cos(\sqrt\lambda\,\theta)+B\sin(\sqrt\lambda\,\theta)$ with $\Theta(-\pi)=\Theta(\pi)$ has $B=0$ or $\sin(\sqrt\lambda\,\pi)=0$ (Lebl, 2026, Example 4.1.5, p. 192).
- Prove that for $\lambda>0$, a solution $\Theta(\theta)=A\cos(\sqrt\lambda\,\theta)+B\sin(\sqrt\lambda\,\theta)$ with $\Theta'(-\pi)=\Theta'(\pi)$ has $A=0$ or $\sin(\sqrt\lambda\,\pi)=0$ (stated without proof in Lebl, 2026, Example 4.1.5, p. 192).
- Prove that for each integer $n\ge0$ the solutions of $r^2R''+rR'-n^2R=0$ on $0<r<1$ are the functions $A+B\log r$ when $n=0$ and $Ar^n+Br^{-n}$ when $n\ge1$, for real constants $A$ and $B$ (used without proof in Lebl, 2026, §4.10.2, p. 266).

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., v6.11, §4.10.2, pp. 265–266, for the separated equations, radial families and exclusion of their unbounded terms; §4.1, Example 4.1.5, p. 192, for the angular classification. In that example the derivative-endpoint check is posed as an exercise in the discussion of positive eigenvalues.
- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, sixth edition, version 6.12 (2026), read; the step locators follow this version.
