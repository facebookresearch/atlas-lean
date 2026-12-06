# Noise sensitivity of critical planar percolation crossings

The left-to-right crossing events of $n \times n$ boxes in critical planar Bernoulli($1/2$) percolation are noise sensitive.

For each $n \ge 1$, let $f_n : \{0, 1\}^{E_n} \to \{0, 1\}$ be the indicator of an open left-to-right crossing of an $n \times n$ box in critical Bernoulli($1/2$) bond percolation on $\mathbb{Z}^2$ (or site percolation on the triangular lattice $\mathbb{T}$). Then there exists an exponent $c > 0$ such that the sum of squared influences satisfies $\mathbb{H}(f_n) = O(n^{-c}) \to 0$; consequently, $(f_n)_{n \ge 1}$ is noise sensitive.

## Depends on

- [Benjamini–Kalai–Schramm sum-of-squared-influences criterion](bks-sum-of-squared-influences-theorem.md)

## Proof depends on

- [Bxp triangular of square](../../percolation/crossings/box-crossing-property-for-positively-associated/transferring-the-box-crossing-property-by-domina/bxp-triangular-of-square.md)
- [Benjamini–Kalai–Schramm sum-of-squared-influences criterion](bks-sum-of-squared-influences-theorem.md)

## Expansion

Break the percolation noise-sensitivity proof into three stages following BKS and Garban–Steif:
1. **Pivotality and four-arm event:** identify the influence $\operatorname{Inf}_e(f_n)$ of an interior edge/site $e$ with the alternating four-arm probability from $e$ to the boundary.
2. **Exponent separation $\alpha_4 > 1$:** use RSW crossing estimates and Kesten's five-arm exponent $\alpha_5 = 2$ (plus Reimer's inequality) to show $\alpha_4 \ge 1 + \eta$, giving $\mathbb{H}(f_n) \lesssim n^2 (n^{-1-\eta})^2 = n^{-2\eta} \to 0$.
3. **Randomized algorithm revealment (Schramm–Steif):** construct a low-revealment exploration algorithm for crossings to obtain quantitative polynomial Fourier decay.

## Sources

- I. Benjamini, G. Kalai, and O. Schramm, *Noise sensitivity of Boolean functions and applications to percolation*, Publ. Math. IHÉS 90 (1999), 5–43, Theorem 1.2.
- C. Garban and J. E. Steif, *Noise Sensitivity of Boolean Functions and Percolation*, Institute of Mathematical Statistics Textbooks 5, Cambridge University Press (2015), [Cambridge University Press](https://doi.org/10.1017/CBO9781139924160), Chapter VI, Theorem VI.3.
