# Indirect Coulomb energy at fixed density

Let $\rho$ be a nonnegative Borel measure on $\mathbb R^3$ with total mass a positive integer $N$. Assume the integral of $|x-y|^{-1}$ against the product measure $\rho\otimes\rho$ is finite, where $|\cdot|$ is the Euclidean norm and the kernel is $+\infty$ on the diagonal. The indirect Coulomb energy at fixed density is

$$
E_{\mathrm{ind}}[\rho]=\inf_{P:\,\rho_P=\rho}\left(W_N(P)-\frac12\int_{\mathbb R^3\times\mathbb R^3}\frac{1}{|x-y|}\,d(\rho\otimes\rho)(x,y)\right).
$$

The infimum ranges over admissible $N$-particle laws $P$ whose one-particle charge measure $\rho_P$ equals $\rho$. Here $W_N(P)$ is the Coulomb energy of $P$, the integral of $\sum_{1\le j<k\le N}|x_j-x_k|^{-1}$; if it is $+\infty$, subtracting the finite Hartree term leaves $+\infty$.

## Depends on

- [Admissible particle law](admissible-n-particle-law.md)
- [One-particle charge measure](one-particle-charge-measure.md)
- [Coulomb Energy](../../MeasureTheory/optimal-transport/monge-minimizers-for-multimarginal-coulomb-trans/coulomb-energy.md): the energy $W_N(P)$, in dimension $3$

## Proof depends on

None.

## Sources

- Mathieu Lewin, Elliott H. Lieb and Robert Seiringer, "Improved Lieb-Oxford bound on the indirect and exchange energies", Letters in Mathematical Physics 112, article 92 (2022), doi:10.1007/s11005-022-01584-5, arXiv:2203.12473v3, §1, pp. 2–3, (2)–(3) and the domain of (3).
