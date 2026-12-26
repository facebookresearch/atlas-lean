# Incremental independent vectors at the smoothing parameter

For dimension $N\ge 1$, fix $\varepsilon>0$ and $\gamma\ge 1$. An input to $\mathrm{IncGIVP}^{\eta_\varepsilon}_\gamma$ consists of a basis $B$ of a full-rank lattice $L\subseteq\mathbb R^N$, a hyperplane $H\subseteq\mathbb R^N$, that is, an affine subspace of dimension $N-1$ (it need not contain the origin), and a finite set $S\subseteq L$ spanning $\mathbb R^N$. The promise, in terms of the smoothing parameter $\eta_\varepsilon(L)$, is

$$
\|S\|:=\max_{v\in S}\|v\|_2\ge\gamma\,\eta_\varepsilon(L).
$$

An answer must lie in $L\setminus H$ and have Euclidean length at most $\|S\|/2$. Restricting $L$ to cyclotomic module lattices of rank $d$ and field degree $n$, with $N=nd$, defines $\mathrm{Mod\text{-}IncGIVP}^{\eta_\varepsilon}_\gamma$.

## Depends on

- [Smoothing parameter of a lattice](../../lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/smoothing-parameter.md)
- [Cyclotomic module lattices in the canonical embedding](cyclotomic-module-lattice.md)

## Sources

- A. Langlois and D. Stehlé, [*Worst-Case to Average-Case Reductions for Module Lattices*](https://perso.ens-lyon.fr/damien.stehle/downloads/MSIS.pdf), authors’ PDF of 15 August 2013, §2, p. 5 (tuple norm), §2.3, p. 9 and §3.2, Definition 3.7 and the paragraph after Theorem 3.8, p. 13. Published in [*Designs, Codes and Cryptography* 75(3), 565–599 (2015)](https://doi.org/10.1007/s10623-014-9938-4).
