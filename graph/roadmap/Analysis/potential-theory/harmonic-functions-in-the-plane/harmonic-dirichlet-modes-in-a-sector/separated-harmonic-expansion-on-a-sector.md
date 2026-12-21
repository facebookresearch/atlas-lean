# Separated harmonic expansion on a sector

For a sector with zero Dirichlet values on its radial edges, put $\nu_n=n\pi/\alpha$ for $n=1,2,\ldots$. The separated harmonic expansion is

$$u(r,\theta)=\sum_{n=1}^{\infty}\left(A_n r^{\nu_n}+B_n r^{-\nu_n}\right)\sin(\nu_n\theta).$$

Here $\nu_n^2$ is the eigenvalue of the **angular** equation $-\Theta''=\nu_n^2\Theta$ with $\Theta(0)=\Theta(\alpha)=0$. For each such mode the radial equation is $r^2R''+rR'-\nu_n^2R=0$. Boundedness at the vertex in an interior sector excludes $B_n$; boundedness at infinity in an exterior sector excludes $A_n$. In an annular sector neither radial power is discarded; Example 6.5.1 matches their coefficients on the two semicircles for the stated half-annulus data.

## Depends on

- [Zero-edge Dirichlet data in a sector](zero-edge-dirichlet-data-in-a-sector.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

- [Dirichlet eigenvalues of $-y'' = \lambda y$ on $(0, \pi)$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/dirichlet-eigenvalues-eq-nat-sq.md): rescale the angle from $(0,\alpha)$ to $(0,\pi)$ to identify the permitted eigenvalues.
- [Second derivative of a Dirichlet sine eigenfunction](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md): rescale the sine eigenfunction from the unit interval to the angular interval.
- [The sine Hilbert basis of $L^2((0, 1))$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): the half-range sine expansion is taken in the angular variable.
- [Radial Euler basis for a sector mode](radial-euler-basis-for-a-sector-mode.md)
- [Bounded-end selection for a sector mode](bounded-end-selection-for-a-sector-mode.md)

## Expansion


The radial Euler basis and bounded-end selection justify the radial factor for each angular sine mode in Ivrii, §6.5.2, (6.5.13)–(6.5.14) and cases (a)–(b), p. 233. The worked annular case is treated in [Matching two circular arcs of a half-annulus](matching-two-circular-arcs-of-a-half-annulus.md). It remains to justify that the angular coefficients of a harmonic solution satisfy the radial equation and to specify in what sense their sine series reconstructs the solution.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=243), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.5.2, (6.5.10)–(6.5.14) and cases (a)–(c), pp. 232–233; radial Euler equation (6.4.3) and power substitution (6.4.8), p. 227; angular Dirichlet problem, Example 4.2.1, (4.2.1)–(4.2.4), pp. 131–132.
