# Quantitative noise sensitivity of critical percolation crossings

Crossing events of critical planar percolation stay noise sensitive when the noise level decays polynomially in the box size; on the triangular lattice, the threshold noise level is the reciprocal of the expected size of the spectral sample.

For a finite set of bits, a set $A$ of configurations and $\varepsilon > 0$, let $N(A, \varepsilon) = \operatorname{var} \mathbb{P}[Y \in A \mid X]$, where $X$ is a uniform random configuration and, given $X$, $Y$ is obtained by flipping each bit of $X$ independently with probability $\varepsilon$.

1. **Schramm–Steif:** let $A_m$ be the event of an open left-to-right crossing of an $(m + 1) \times m$ box in critical bond percolation on $\mathbb{Z}^2$. There exists $\gamma > 0$ such that $\lim_{m \to \infty} N(A_m, m^{-\gamma}) = 0$. For critical site percolation on the triangular lattice, with $A'_m$ the event of a left-right crossing of a domain approximating a square of side length $m$, $\lim_{m \to \infty} N(A'_m, m^{-\gamma}) = 0$ for all $\gamma < 1/8$.
2. **Garban–Pete–Schramm:** for critical site percolation on the triangular lattice, let $f_R$ be the indicator of a left-right crossing of $RQ$ for a fixed quad $Q$, let $S_{f_R}$ be its spectral sample, and let $y$ be an $\varepsilon_R$-noisy version of $x$, where $\varepsilon_R \in (0, 1)$. If $\lim_{R \to \infty} \mathbb{E}|S_{f_R}|\, \varepsilon_R = \infty$, then $\lim_{R \to \infty} \bigl(\mathbb{E}[f_R(x) f_R(y)] - \mathbb{E}[f_R(x)]\, \mathbb{E}[f_R(y)]\bigr) = 0$, while if $\lim_{R \to \infty} \mathbb{E}|S_{f_R}|\, \varepsilon_R = 0$, then $\lim_{R \to \infty} \bigl(\mathbb{E}[f_R(x) f_R(y)] - \mathbb{E}[f_R(x)^2]\bigr) = 0$. Moreover, $\mathbb{E}|S_{f_R}| / \mathbb{E}|S_{f_r}| \asymp (R/r)^{3/4 + o(1)}$ as $R/r \to \infty$ with $r \ge 1$.

## Depends on

- [Noise sensitivity of critical planar percolation crossings](noise-sensitivity-of-critical-planar-percolation.md)

## Proof depends on

- [Bxp triangular of square](../../percolation/crossings/box-crossing-property-for-positively-associated/transferring-the-box-crossing-property-by-domina/bxp-triangular-of-square.md)
- [Noise sensitivity of critical planar percolation crossings](noise-sensitivity-of-critical-planar-percolation.md)

## Sources

- O. Schramm and J. E. Steif, *Quantitative noise sensitivity and exceptional times for percolation*, Ann. of Math. (2) 171 (2010), 619–672, arXiv:math/0504586, Theorems 1.6 and 1.7 and the definition of $N(A, \epsilon)$ before Definition 1.4, [Annals](https://doi.org/10.4007/annals.2010.171.619).
- C. Garban, G. Pete, and O. Schramm, *The Fourier spectrum of critical percolation*, Acta Math. 205 (2010), 19–104, arXiv:0803.3750, Corollary 1.2 and (1.6), [Springer](https://doi.org/10.1007/s11511-010-0051-x).
- C. Garban and J. E. Steif, *Noise Sensitivity of Boolean Functions and Percolation*, Institute of Mathematical Statistics Textbooks 5, Cambridge University Press (2015), [Cambridge University Press](https://doi.org/10.1017/CBO9781139924160), Chapter VIII.
