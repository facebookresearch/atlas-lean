# Fuoss-Katchalsky-Lifson exact cylindrical Poisson-Boltzmann solution

In the salt-free cell model of a charged rod, the Poisson-Boltzmann equation has an exact solution; for charge parameter $\xi>1$ exactly the fraction $1-1/\xi$ of counterions lies within the Manning radius, and this is the dilution limit of the fraction near the rod.

Let a cylinder of radius $a>0$ with charge parameter $\xi>1$ sit on the axis of a coaxial cell of radius $R>a$ with monovalent point counterions and no salt. The reduced counterion potential energy $y(r)$, $a\le r\le R$, solves $y''+y'/r=-\kappa^2e^{-y}$ for a constant $\kappa>0$, with $y'(a)=2\xi/a$ and $y'(R)=0$; by Gauss's law the fraction of counterions in $a\le s\le r$ is $P(r)=1-ry'(r)/(2\xi)$.

**Theorem (Fuoss, Katchalsky and Lifson, 1951).** Under the hypotheses above the solution is

$$
ry'(r)=2-2\gamma\tan\Bigl(\gamma\ln\frac{r}{R_M}\Bigr),\qquad \gamma\ln\frac Ra=\arctan\frac1\gamma+\arctan\frac{\xi-1}{\gamma},
$$

where the equation for $\gamma>0$ has a unique solution and $R_M\in(a,R)$ is given by $\gamma\ln(R_M/a)=\arctan((\xi-1)/\gamma)$. Consequently $P(R_M)=1-1/\xi$ for every $R>a$, and for each fixed $c>1$

$$
\lim_{R/a\to\infty}P(ca)=\frac{\xi-1}{\xi}\cdot\frac{(\xi-1)\ln c}{1+(\xi-1)\ln c},\qquad \lim_{c\to\infty}\lim_{R/a\to\infty}P(ca)=1-\frac1\xi .
$$

## Depends on

None.

## Proof depends on

- [Prescribed surface potential](../membrane-electrostatics-and-mechanics/gouy-chapman/exists-unique-potential.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Salt-free cylindrical cell model, the radial Poisson-Boltzmann equation and Gauss's law for the enclosed counterion fraction
2. Liouville substitution w = y - 2 ln r and the explicit cosine solution with its transcendental equation, unique for every charge parameter above one
3. Exact Manning-radius identity and the iterated dilution limit of the counterion fraction within a fixed multiple of the rod radius

## Sources

- [R. M. Fuoss, A. Katchalsky and S. Lifson, *The potential of an infinite rod-like molecule and the distribution of the counter ions*, Proc. Natl. Acad. Sci. USA 37 (1951), 579-589](https://doi.org/10.1073/pnas.37.9.579)
