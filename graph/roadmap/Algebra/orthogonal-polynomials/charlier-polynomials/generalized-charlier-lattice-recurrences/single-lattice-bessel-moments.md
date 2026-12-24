# Bessel evaluation of the zeroth and first generalized Charlier moments

Let $a,\beta>0$ be real and give each integer $k\ge0$ weight $w_k=a^k/((\beta)_k k!)$, using the rising factorial. For $j\in\{0,1\}$ let $m_j=\sum_{k=0}^{\infty}k^j w_k$, with $k^0=1$ also at $k=0$. Then

$$
m_j=\Gamma(\beta)a^{(j+1-\beta)/2} I_{\beta+j-1}(2\sqrt a)\qquad(j\in\{0,1\}).
$$

Here $\Gamma(s)=\int_0^{\infty}t^{s-1}e^{-t}\,dt$ for $s>0$, and the modified Bessel function of the first kind for $\nu>-1$ and $z>0$ is $I_\nu(z)=\sum_{\ell=0}^{\infty}(z/2)^{2\ell+\nu}/(\ell!\Gamma(\ell+\nu+1))$.

## Depends on

- [Rising factorial](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/markov-equivalence-and-bayesian-network-scores/rising.md)

## Proof depends on

None.

## Sources

- Christophe Smet and Walter Van Assche, “Orthogonal polynomials on a bi-lattice,” Constructive Approximation 36 (2012), 215–242, doi:10.1007/s00365-011-9145-8; arXiv:1101.1817v1, Section 2.1, Theorem 2.1 and its proof, Bessel series on p. 7 and moment evaluations immediately before (2.19) on p. 8.
