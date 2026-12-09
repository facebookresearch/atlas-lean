# The basic reproduction number as a weighted mean

This page relates two quantities in a linear metapopulation. The first is the basic reproduction number, the spectral radius of the next-generation matrix. The second is the set of lifetime offspring numbers of individuals that start on single habitat patches.

**Setting.** A linear metapopulation model $x'=Ax$ on $n$ habitat patches has $A=F-V$. Here $F\ge0$ holds births (larvae produced on patch $j$ and settling on patch $i$), and $V$ is a nonsingular M-matrix holding deaths and adult movement, so that $V^{-1}\ge0$. Let $K=FV^{-1}=[k_{ij}]$ be the next-generation matrix and $R_j=\sum_ik_{ij}$ the lifetime number of offspring of an individual starting on patch $j$. The basic reproduction number is $\mathcal R_0=\rho(K)$, where $\rho(K)$ is the spectral radius of $K$, the largest modulus of its eigenvalues. A **right Perron eigenvector** of $K$ is a vector $v=(v_1,\dots,v_n)\neq0$ with $Kv=\rho(K)v$.

**Lemma.** If $v$ is the right Perron eigenvector of $K$ normalized by $\sum_iv_i=1$, then $\mathcal R_0=\rho(K)=\sum_jR_jv_j$. This holds with no further assumptions.

## Expansion

The weighted-mean identity is just $\mathbf 1^{\mathsf T}Kv=\mathcal R_0\mathbf 1^{\mathsf T}v$, where $\mathbf 1$ is the vector of ones.

## Sources

- Peter D. Harrington, Mark A. Lewis, P. van den Driessche, "A framework for studying transients in marine metapopulations", arXiv:2103.09747 (2021), Section 5 (Lemma on $\mathcal R_0=\sum_jR_jv_j$), <https://doi.org/10.48550/arXiv.2103.09747>.
