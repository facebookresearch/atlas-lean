# Reduction from module independent vectors to Module-SIS

Let $K$ be a cyclotomic field of degree $n$ with ring of integers $R$. For any module rank $d\ge1$, use $N=nd$ as the growing dimension. Choose $\varepsilon(N)>0$ negligible, that is, $N^{-\omega(1)}$. Let $m,q$ be positive integers and $\beta>0$, $\gamma\ge 1$ real, all functions of $N$. Suppose $m$ and $\log q$ are polynomially bounded in $N$ and

$$
\gamma\ge\beta\sqrt N\,\omega(\sqrt{\log N}),
\qquad q\ge\beta\sqrt N\,\omega(\log N),
$$

where each $\omega(f)$ stands for a function growing faster than every constant multiple of $f$.

There is a probabilistic polynomial-time reduction from worst-case $\mathrm{Mod\text{-}GIVP}^{\eta_\varepsilon}_\gamma$ to average-case $\mathrm{M\text{-}SIS}_{q,m,\beta}$. Given a polynomial-time oracle that succeeds with non-negligible probability on $m$ independent uniform columns in $(R/qR)^d$ with the canonical Euclidean bound $\beta$, the reduction solves the following problem in polynomial time with high probability on every input: from a lattice basis of a rank-$d$ module $M\subseteq K^d$, return $N$ real-linearly independent vectors of $M$ of length at most $\gamma\eta_\varepsilon(M)$, where $\eta_\varepsilon$ is the smoothing parameter.

## Expansion

Separate the polynomial-time basis preparation and discrete Gaussian sampling required at the chosen width (§3.2, p. 13 and Theorem 2.3, p. 8).

## Depends on

- [Cyclotomic module lattices in the canonical embedding](cyclotomic-module-lattice.md)
- [Shortest vector, independent vectors and guaranteed distance decoding problems](../../lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/svp-sivp-givp-and-gdd.md)
- [Smoothing parameter of a lattice](../../lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/smoothing-parameter.md)
- [Module-SIS with the canonical Euclidean norm](canonical-norm-module-sis.md)
- [Probabilistic polynomial-time Turing machines](../../../security-games/asymptotic-security/probabilistic-polynomial-time-turing-machines.md)
- [Negligible advantage](../../../security-games/asymptotic-security/negligible-adv.md)

## Proof depends on

- [Lattice-preserving reduction to incremental independent vectors](lattice-preserving-incremental-reduction.md)
- [Gaussian combining step for Module-SIS](module-sis-combining-step.md)
- [Statistical distance of the Module-SIS challenge from uniform](module-sis-challenge-distance.md)
- [The Module-SIS combination escapes a prescribed hyperplane](module-sis-hyperplane-escape.md)
- [Membership and length of the Module-SIS combination](module-sis-combination-length.md)

## Sources

- A. Langlois and D. Stehlé, [*Worst-Case to Average-Case Reductions for Module Lattices*](https://perso.ens-lyon.fr/damien.stehle/downloads/MSIS.pdf), authors’ PDF of 15 August 2013, §2, p. 5, §2.2, pp. 7–8, §3.1, Definition 3.5 and Theorem 3.6, p. 12 and §3.2, pp. 13–14. Published in [*Designs, Codes and Cryptography* 75(3), 565–599 (2015)](https://doi.org/10.1007/s10623-014-9938-4).
