# Uniform extraction at a moving simple pole

Take $0<\rho<R$ and holomorphic functions $N(z,u),D(z,u)$ on a neighbourhood of $|z|\le R$, $|u-1|<\epsilon$ for some $\epsilon>0$. At $u=1$ suppose $D(\cdot,1)$ has exactly one zero in $|z|\le R$, simple at $\rho$, and $N(\rho,1)\ne0$. Let $\rho(u)$ be the analytic root through $\rho$. For each fixed $r\in(\rho,R)$, there is a fixed closed disk about $u=1$ with $\sup_u|\rho(u)|<r$ on which

$$[z^n]\frac{N(z,u)}{D(z,u)}=c(u)\rho(u)^{-n}+O(r^{-n}),\qquad c(u)=-\frac{N(\rho(u),u)}{\rho(u)D_z(\rho(u),u)}.$$

The coefficient is taken at $z=0$, the error is uniform on the parameter disk, and $c(u)$ is nonzero there.

## Expansion

Missing: the holomorphic simple-root bridge for the moving zero (Theorem B.4, p. 753).

## Depends on

None.

## Proof depends on

- [Rouché's theorem on a disc](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md)
- [Meromorphic coefficient expansion on a disc](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/meromorphic-disc-coefficients.md)

## Sources

The estimate uses the authors’ corrections on pp. 656–657: the disk is in modulus and the pole term is subtracted from the outer contour contribution.

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.6, Theorem IX.9(i)–(ii) and proof, Eqs. (40)–(41) and the following coefficient estimate, pp. 656–657; §IV.5, Theorem IV.10 and contour proof, pp. 258–259; Appendix B.5, Theorem B.4 and Note B.16(i), p. 753](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [book errata](https://ac.cs.princeton.edu/errata), pp. 656–657, disk and negative residue in and after Eqs. (40)–(41).
- Pinned Mathlib implementation inputs: [OpenPartialHomeomorph.hasFPowerSeriesAt_symm for the triangular inverse](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Inverse.lean).
