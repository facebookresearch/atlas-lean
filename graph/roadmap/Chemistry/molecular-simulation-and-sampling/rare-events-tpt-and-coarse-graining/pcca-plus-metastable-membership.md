# Robust Perron Cluster Analysis (PCCA+) of Metastable Sets

Linear transformations of the dominant eigenvectors of a reversible Markov chain into nonnegative membership functions summing to one give coarse chains whose metastability is at most the sum of the dominant eigenvalues, and for nearly uncoupled chains the memberships converge to indicators of the metastable blocks.

(i) Let $P\in\mathbb R^{n\times n}$ be an irreducible stochastic matrix reversible with respect to $\pi$, so $\pi_i>0$, $\sum_i\pi_i=1$ and $D_\pi P=P^{\mathsf T}D_\pi$ with $D_\pi=\mathrm{diag}(\pi)$, and let $1=\lambda_1\ge\lambda_2\ge\dots\ge\lambda_n$ be its real eigenvalues. Fix $k\le n$ with $\lambda_k\ge0$ and let $X\in\mathbb R^{n\times k}$ satisfy $PX=X\Lambda$ with $\Lambda=\mathrm{diag}(\lambda_1,\dots,\lambda_k)$, $X^{\mathsf T}D_\pi X=I_k$ and first column $\mathbf 1$. Let $A\in\mathbb R^{k\times k}$ be nonsingular with $\chi=XA$ entrywise nonnegative and $\chi\mathbf 1_k=\mathbf 1_n$. Then $\tilde\pi_j=\pi^{\mathsf T}\chi_{\cdot j}>0$, the coarse matrix

$$
P_c=\mathrm{diag}(\tilde\pi)^{-1}\chi^{\mathsf T}D_\pi P\chi
$$

is stochastic, and its metastability satisfies $\mathrm{tr}(P_c)\le\sum_{i=1}^k\lambda_i$.

(ii) Let $\varepsilon\mapsto P(\varepsilon)$, $\varepsilon\in[0,\varepsilon_0]$, be a continuous family of stochastic matrices, each reversible with respect to some $\pi(\varepsilon)>0$ depending continuously on $\varepsilon$, irreducible for $\varepsilon>0$, such that $P(0)$ is block diagonal, after a permutation, with $k$ irreducible aperiodic blocks indexed by $C_1,\dots,C_k$. Then for all small $\varepsilon>0$ the $k$ largest eigenvalues of $P(\varepsilon)$ tend to $1$ and are separated from the others, and for any $X(\varepsilon)$ as in (i) there are nonsingular $A(\varepsilon)$ with $\chi(\varepsilon)=X(\varepsilon)A(\varepsilon)$ entrywise nonnegative, $\chi(\varepsilon)\mathbf 1_k=\mathbf 1_n$, and, after relabelling columns, $\chi(\varepsilon)\to[\mathbf 1_{C_1},\dots,\mathbf 1_{C_k}]$ as $\varepsilon\to0$; consequently $\mathrm{tr}(P_c(\varepsilon))\to k$.

## Context

PCCA+ is the standard algorithm for turning the slow eigenvectors of a molecular Markov model into metastable conformational states with soft, fuzzy memberships. The trace bound shows that no coarse-graining into $k$ fuzzy states can be more metastable than the spectrum allows, and the perturbation result recovers the crisp metastable sets in the nearly decoupled limit.

## Depends on

None.

## Proof depends on

None.

## Expansion

For (i), $X^{\mathsf T}D_\pi PX=\Lambda$ gives $\chi^{\mathsf T}D_\pi P\chi=A^{\mathsf T}\Lambda A$, so with $D=\mathrm{diag}(\tilde\pi)$ one has $\mathrm{tr}(P_c)=\sum_i\lambda_i(AD^{-1}A^{\mathsf T})_{ii}$. The matrix $S=D^{-1}\chi^{\mathsf T}D_\pi\chi=D^{-1}A^{\mathsf T}A$ is entrywise nonnegative with unit row sums, so $D^{-1/2}A^{\mathsf T}AD^{-1/2}$, which is similar to $S$, is symmetric positive semidefinite with eigenvalues at most $1$; hence $AD^{-1}A^{\mathsf T}\preceq I$, its diagonal entries are at most $1$, and $\lambda_i\ge0$ gives the bound, while stochasticity of $P_c$ follows from $\chi\mathbf 1=\mathbf 1$ and $D_\pi\mathbf 1=\pi$. For (ii), irreducible aperiodic blocks make $1$ an eigenvalue of $P(0)$ of multiplicity exactly $k$ with all other eigenvalues of modulus below $1$, and continuity of spectral projections shows that the dominant invariant subspace of $P(\varepsilon)$ converges to the span of the block indicators; the rows of $X(\varepsilon)$ therefore cluster near $k$ affinely independent points, and taking $A(\varepsilon)$ to be the barycentric coordinate map of a slightly enlarged simplex around these points gives feasible memberships converging to the indicators, with $P_c(\varepsilon)\to I_k$. Prerequisites: spectral theory of reversible stochastic matrices, continuity of spectral projections under perturbation, and barycentric coordinates for simplices.

## Sources

- P. Deuflhard, M. Weber, Robust Perron cluster analysis in conformation dynamics, Linear Algebra Appl. 398 (2005) 161-184. [doi:10.1016/j.laa.2004.10.026](https://doi.org/10.1016/j.laa.2004.10.026)
- P. Deuflhard, W. Huisinga, A. Fischer, C. Schutte, Identification of almost invariant aggregates in reversible nearly uncoupled Markov chains, Linear Algebra Appl. 315 (2000) 39-59. [doi:10.1016/S0024-3795(00)00095-1](https://doi.org/10.1016/S0024-3795%2800%2900095-1)
