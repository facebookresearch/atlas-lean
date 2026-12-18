# Formal continued fractions for excursions

Let $H_m(z)$ count weighted excursions at integer floor $m\ge0$ with no ceiling, by length. Put $g_j(x)=(1-c_jz-a_jb_{j+1}z^2x)^{-1}$ using the departure weights. The series $H_m$ is the formal coefficientwise limit of $g_m\circ\cdots\circ g_{h-1}(0)$ as the integer ceiling $h$ tends to infinity. In the Jacobi fraction for $H_0$ the numerator is $\mu_0=1$, the coefficients are $\alpha_m=c_m$ and $\beta_{m+1}=a_mb_{m+1}$, and the tails $H_m$ satisfy

$$(1-c_mz-a_mb_{m+1}z^2H_{m+1}(z))H_m(z)=1.$$

## Depends on

- [Weighted altitude excursions](weighted-altitude-excursions.md)
- [Jacobi continued fraction expansion](../../../../riordan-arrays-transforms/hankel-continued-fractions/hankel-transforms-and-jacobi-continued-fractions/has-jacobi-fraction.md)

## Proof depends on

- [Finite continued fractions for bounded excursions](finite-excursion-continued-fraction.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, [§V.4.1, (50) and Proposition V.3(i), (iii), (55)–(57) and the ceiling-limit and index-shift proof, printed pp. 320, 322–323](https://ac.cs.princeton.edu/home/AC.pdf).
- [F&S author errata](https://ac.cs.princeton.edu/errata/), p. 321 entry of 15 April 2021 on floor versus ceiling; compare the floor notation in (57) on p. 322.
