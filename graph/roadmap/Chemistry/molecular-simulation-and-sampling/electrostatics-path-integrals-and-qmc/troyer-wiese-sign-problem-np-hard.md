# Troyer-Wiese NP-Hardness of the Fermion Sign Problem

When quantum Monte Carlo weights can be negative, the average sign is $\langle s\rangle=Z/Z_{|\cdot|}=e^{-\beta N\Delta f}$, so its relative statistical error grows exponentially in $\beta N$. A generic polynomial-time cure for the sign problem would solve an NP-complete spin-glass problem in polynomial time.

**Average sign.** Let $\mathcal{C}$ be a countable configuration space and $w:\mathcal{C}\to\mathbb{R}$ a weight with $Z_{|\cdot|}=\sum_c|w(c)|<\infty$ and $Z=\sum_cw(c)>0$, arising from a system of $N$ particles or sites at inverse temperature $\beta>0$. Let $s(c)=\operatorname{sgn}w(c)$, let $\langle\cdot\rangle_{|\cdot|}$ be expectation under $p(c)=|w(c)|/Z_{|\cdot|}$, and define the free-energy densities $f=-\frac{1}{\beta N}\log Z$, $f_{|\cdot|}=-\frac{1}{\beta N}\log Z_{|\cdot|}$ and $\Delta f=f-f_{|\cdot|}\ge0$.

**Spin-glass decision problem.** For a finite subgraph $\Gamma=(\mathcal{V},\mathcal{E})$ of the cubic lattice $\mathbb{Z}^3$ with $N=|\mathcal{V}|$, couplings $J_{ij}\in\{-1,0,1\}$, and an integer $K$, the problem asks whether some $\sigma\in\{\pm1\}^{\mathcal{V}}$ has $E(\sigma)=-\sum_{ij\in\mathcal{E}}J_{ij}\sigma_i\sigma_j\le K$. This problem is NP-complete.

**Theorem.** (a) $\langle s\rangle_{|\cdot|}=Z/Z_{|\cdot|}=e^{-\beta N\Delta f}$. The sample mean $\bar s_M$ of $M$ independent draws from $p$ satisfies

$$
\frac{\sqrt{\operatorname{Var}(\bar s_M)}}{\langle s\rangle_{|\cdot|}}=\frac{\sqrt{1-e^{-2\beta N\Delta f}}}{\sqrt M}\,e^{\beta N\Delta f},
$$

so a fixed relative accuracy requires $M$ growing like $e^{2\beta N\Delta f}$ whenever $\Delta f>0$.

(b) Consider the quantum Hamiltonian $\hat H_J=-\sum_{ij\in\mathcal{E}}J_{ij}\sigma_i^x\sigma_j^x$, written in the $\sigma^z$ basis, in which its off-diagonal matrix elements carry both signs and its world-line or series-expansion weights are not all nonnegative. Its absolute-weight counterpart is the ferromagnet with couplings $|J_{ij}|$. Suppose an algorithm, given any such $(\Gamma,J)$, $\beta>0$ and $\epsilon>0$, outputs the thermal energy $\langle\hat H_J\rangle_\beta$ within $\epsilon$ in time polynomial in $N$, $\beta$ and $1/\epsilon$. Then the spin-glass decision problem is solvable in polynomial time, and hence $\mathrm{P}=\mathrm{NP}$.

## Context

The sign problem is the central obstacle to quantum Monte Carlo for fermions and frustrated magnets. This result separates its two aspects: exponential statistical cost for a given representation, and the impossibility, unless $\mathrm{P}=\mathrm{NP}$, of a generic algorithm that removes it for all models.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (a) is direct: $\langle s\rangle_{|\cdot|}=\sum_cw(c)/Z_{|\cdot|}$, and $s^2=1$ gives $\operatorname{Var}(s)=1-\langle s\rangle^2$. For (b), $\hat H_J$ is diagonal in the $\sigma^x$ basis with spectrum $\{E(\sigma)\}$, so $\langle\hat H_J\rangle_\beta$ equals the classical thermal energy. Because energies are integers, $\langle E\rangle_\beta-E_{\min}\le|\mathcal{E}|\,2^Ne^{-\beta}$, so $\beta=N\log2+\log(4|\mathcal{E}|)$ and $\epsilon=1/4$ give the ground-state energy to within $1/2$. Comparing with $K$ decides the instance in polynomial time. NP-completeness of the three-dimensional $\pm J$ spin-glass ground-state problem (Barahona) closes the argument. Prerequisites: Barahona's NP-completeness theorem for three-dimensional $\pm J$ Ising spin glasses, polynomial-time reductions, the series-expansion representation of quantum partition functions, and elementary Boltzmann tail bounds.

## Sources

- M. Troyer, U.-J. Wiese, Computational complexity and fundamental limitations to fermionic quantum Monte Carlo simulations, Phys. Rev. Lett. 94 (2005) 170201. [doi:10.1103/PhysRevLett.94.170201](https://doi.org/10.1103/PhysRevLett.94.170201)
- E. Y. Loh, J. E. Gubernatis, R. T. Scalettar, S. R. White, D. J. Scalapino, R. L. Sugar, Sign problem in the numerical simulation of many-electron systems, Phys. Rev. B 41 (1990) 9301-9307. [doi:10.1103/PhysRevB.41.9301](https://doi.org/10.1103/PhysRevB.41.9301)
