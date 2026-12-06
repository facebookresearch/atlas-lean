# Quantitative noise sensitivity of critical percolation crossings

Crossing events of critical planar percolation stay noise sensitive when the noise level decays polynomially in the box size, sharply at rate $n^{-3/4}$ on the triangular lattice.

For each $n \ge 1$, let $f_n : \{0, 1\}^{E_n} \to \{0, 1\}$ be the indicator of an open left-to-right crossing of an $n \times n$ box in critical Bernoulli($1/2$) bond percolation on $\mathbb{Z}^2$ (or site percolation on the triangular lattice $\mathbb{T}$). Then:

1. **Schramm–Steif:** there is an exponent $\alpha > 0$ such that $\operatorname{Cov}(f_n(\omega), f_n(\omega^{\varepsilon_n})) \to 0$ for every sequence $\varepsilon_n$ with $\varepsilon_n n^\alpha \to \infty$.
2. **Garban–Pete–Schramm:** for site percolation on $\mathbb{T}$, this holds with $\alpha = 3/4$, and $\alpha = 3/4$ is sharp, matching the four-arm exponent $5/4$.

## Depends on

- [Noise sensitivity of critical planar percolation crossings](noise-sensitivity-of-critical-planar-percolation.md)

## Proof depends on

- [Bxp triangular of square](../../percolation/crossings/box-crossing-property-for-positively-associated/transferring-the-box-crossing-property-by-domina/bxp-triangular-of-square.md)
- [Noise sensitivity of critical planar percolation crossings](noise-sensitivity-of-critical-planar-percolation.md)

## Sources

- O. Schramm and J. E. Steif, *Quantitative noise sensitivity and exceptional times for percolation*, Ann. of Math. (2) 171 (2010), 619–672, [Annals](https://doi.org/10.4007/annals.2010.171.619).
- C. Garban, G. Pete, and O. Schramm, *The Fourier spectrum of critical percolation*, Acta Math. 205 (2010), 19–104, Theorem 1.1, [Springer](https://doi.org/10.1007/s11511-010-0051-x).
- C. Garban and J. E. Steif, *Noise Sensitivity of Boolean Functions and Percolation*, Institute of Mathematical Statistics Textbooks 5, Cambridge University Press (2015), [Cambridge University Press](https://doi.org/10.1017/CBO9781139924160), Chapter VIII.
