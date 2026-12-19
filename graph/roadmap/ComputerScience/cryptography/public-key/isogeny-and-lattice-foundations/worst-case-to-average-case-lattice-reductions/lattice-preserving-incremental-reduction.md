# Lattice-preserving reduction to incremental independent vectors

Let $\varepsilon(N)>0$ and $\gamma(N)\ge 1$ be functions of the lattice dimension $N$. In $\mathrm{GIVP}^{\eta_\varepsilon}_\gamma$, the input is a basis of a full-rank Euclidean lattice $L$ of dimension $N$. The goal is to return $N$ real-linearly independent vectors of $L$, each of length at most $\gamma\eta_\varepsilon(L)$, where $\eta_\varepsilon$ is the smoothing parameter.

There is a probabilistic polynomial-time reduction from this problem to $\mathrm{IncGIVP}^{\eta_\varepsilon}_\gamma$, with worst-case inputs and high success probability on both sides. The oracle queries keep the lattice $L$ unchanged. In particular, for $L$ a rank-$d$ module lattice over a cyclotomic field of degree $n$, $N=nd$, this reduces the restricted problem $\mathrm{Mod\text{-}GIVP}^{\eta_\varepsilon}_\gamma$ to $\mathrm{Mod\text{-}IncGIVP}^{\eta_\varepsilon}_\gamma$.

## Depends on

- [Shortest vector, independent vectors and guaranteed distance decoding problems](../../lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/svp-sivp-givp-and-gdd.md)
- [Smoothing parameter of a lattice](../../lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/smoothing-parameter.md)
- [Cyclotomic module lattices in the canonical embedding](cyclotomic-module-lattice.md)
- [Incremental independent vectors at the smoothing parameter](incremental-independent-vectors.md)
- [Probabilistic polynomial-time Turing machines](../../../security-games/asymptotic-security/probabilistic-polynomial-time-turing-machines.md)

## Sources

- A. Langlois and D. Stehlé, [*Worst-Case to Average-Case Reductions for Module Lattices*](https://perso.ens-lyon.fr/damien.stehle/downloads/MSIS.pdf), authors’ PDF of 15 August 2013, §2.2, pp. 7–8 and §3.2, Theorem 3.8 and the following paragraph, p. 13. Published in [*Designs, Codes and Cryptography* 75(3), 565–599 (2015)](https://doi.org/10.1007/s10623-014-9938-4).
