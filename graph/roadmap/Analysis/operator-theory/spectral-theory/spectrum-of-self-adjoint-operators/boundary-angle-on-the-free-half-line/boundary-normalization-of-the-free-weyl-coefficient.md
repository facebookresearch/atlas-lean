# Boundary normalization of the free Weyl coefficient

Consider $-u''=zu$ on $0<x<\infty$, with boundary condition $\cos\alpha\,u(0)-\sin\alpha\,u'(0)=0$, $0\le\alpha<\pi$. A prime denotes the spatial derivative; at the regular left endpoint it denotes the right-hand derivative (the trace of the slope from $x>0$). The initial-value solutions are defined for $z\in\mathbb C$. Choose the two solutions $c_\alpha,s_\alpha$ by their initial values and slopes:

$$ (c_\alpha,c'_\alpha)(z,0)=(\cos\alpha,-\sin\alpha),\qquad (s_\alpha,s'_\alpha)(z,0)=(\sin\alpha,\cos\alpha). $$

For $z\in\mathbb C\setminus\mathbb R$ the free Weyl coefficient $m_\alpha(z)$ is the coefficient for which $c_\alpha(z,\cdot)+m_\alpha(z)s_\alpha(z,\cdot)$ is square integrable at infinity, with respect to $dx$. The coefficient of $c_\alpha$ is fixed at one. The left boundary condition selects $s_\alpha$, not this right square-integrable combination.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Right derivative of the pressure](../../../../../StatisticalMechanics/random-cluster-model/convexity-of-the-free-energy-and-edge-densities/pressure-right-deriv.md): the right difference quotient at zero applies separately to the real and imaginary parts of a solution.
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=247), AMS Graduate Studies in Mathematics 157, §9.2, p. 224, (9.25); §9.3, pp. 234–235, (9.44)–(9.45), (9.51)–(9.54), specialized to the example on p. 237.
