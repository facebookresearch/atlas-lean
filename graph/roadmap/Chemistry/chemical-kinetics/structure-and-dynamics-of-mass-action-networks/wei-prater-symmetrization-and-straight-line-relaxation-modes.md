# Wei–Prater symmetrization and straight-line relaxation modes for detailed-balanced monomolecular networks

A reversible first-order reaction network obeying detailed balance has a rate matrix similar to a symmetric negative semidefinite matrix, so all eigenvalues are real and nonpositive and the dynamics splits into straight-line modes that relax monotonically to equilibrium.

Let $n\ge1$ species $A_1,\dots,A_n$ react by first-order steps $A_j\to A_i$ with rate constants $k_{ij}\ge0$ ($i\ne j$), and let concentrations $c\in\mathbb{R}^n$ evolve by

$$\dot c=Kc,\qquad K_{ij}=k_{ij}\ (i\ne j),\qquad K_{jj}=-\sum_{i\ne j}k_{ij}.$$

Assume the network is reversible ($k_{ij}>0\iff k_{ji}>0$), its reaction graph on $\{1,\dots,n\}$ is connected, and there is $c^*\in\mathbb{R}^n_{>0}$ satisfying detailed balance

$$k_{ij}\,c^*_j=k_{ji}\,c^*_i\qquad\text{for all }i\ne j .$$

Let $D=\operatorname{diag}(c^*)$.

*Theorem.* (1) $S=D^{-1/2}KD^{1/2}$ is symmetric, and $-S$ is positive semidefinite with $\ker S=\operatorname{span}(D^{1/2}\mathbf{1})$; explicitly $x^{\mathsf T}Sx=-\frac12\sum_{i\ne j}k_{ij}c^*_j\bigl(x_i/\sqrt{c^*_i}-x_j/\sqrt{c^*_j}\bigr)^2$. (2) Hence $K$ is diagonalizable with real eigenvalues $0=\lambda_0>\lambda_1\ge\dots\ge\lambda_{n-1}$, the eigenvalue $0$ is simple with eigenvector $c^*$, and eigenvectors $v_1,\dots,v_{n-1}$ for $\lambda_1,\dots,\lambda_{n-1}$ can be chosen orthonormal for the inner product $\langle u,w\rangle_{D^{-1}}=\sum_iu_iw_i/c^*_i$, and orthogonal to $c^*$, so $\sum_iv_{m,i}=0$ for $m\ge1$. (3) Every solution is

$$c(t)=\frac{\sum_ic_i(0)}{\sum_ic^*_i}\,c^*+\sum_{m=1}^{n-1}\langle c(0),v_m\rangle_{D^{-1}}\,e^{\lambda_mt}\,v_m ,$$

so the total amount $\sum_ic_i$ is conserved, each line $\{c_\infty+sv_m:s\in\mathbb{R}\}$ through the equilibrium $c_\infty$ of the same total amount is invariant (straight-line reaction paths), and $\|c(t)-c_\infty\|_{D^{-1}}$ is nonincreasing and tends to $0$ exponentially.

## Context

Graduate chemical kinetics and chemical engineering. Wei and Prater used these characteristic straight-line modes to determine all rate constants of isomerization networks from a few experiments. Without detailed balance the rate matrix can have complex eigenvalues and damped oscillations.

## Depends on

- [Is Detailed Balanced](../../../Biology/systems-biology/reaction-network-structure/weakly-reversible-deficiency-zero-realizations/complex-detailed-balance/is-detailed-balanced.md)

## Proof depends on

None.

## Expansion

Symmetry: $S_{ij}=k_{ij}\sqrt{c^*_j/c^*_i}$, and detailed balance gives $S_{ij}=S_{ji}$. The quadratic-form identity follows by expanding the square and using $K_{jj}=-\sum_{i\ne j}k_{ij}$; it vanishes iff $x_i/\sqrt{c^*_i}$ is constant along every edge, hence (connectedness) on all vertices. The spectral theorem for $S$ transfers to $K$ through the similarity, $D^{-1}$-orthogonality is Euclidean orthogonality of $D^{-1/2}v_m$, and $\sum_iv_{m,i}=\langle v_m,c^*\rangle_{D^{-1}}=0$. A good expansion adds planned pages for the rate matrix of a monomolecular network and its column-sum-zero property, and for the similarity transfer of the spectral theorem from $S$ to $K$, and then states parts (1)–(3) separately.

## Sources

- J. Wei and C. D. Prater, *The structure and analysis of complex reaction systems*, Advances in Catalysis 13 (1962), 203–392, doi:10.1016/s0360-0564(08)60289-8.
