# Sedentary patches: initial growth iff source

This page concerns metapopulations in which adults on some patches never move while their larvae disperse. It asks how the initial growth of the total population, started from one individual on such a patch, relates to whether that patch is a source or a sink.

**Setting.** A linear metapopulation model $x'=Ax$ on $n$ habitat patches has $A=F-V$ with entries $a_{ij}$. Here $F\ge0$ holds births (larvae produced on patch $j$ and settling on patch $i$), and $V$ is a nonsingular M-matrix holding deaths and adult movement. Let $\lambda_j=\sum_ia_{ij}$ be the initial growth rate of the total population started from one individual on patch $j$. Let $K=FV^{-1}=[k_{ij}]$ be the next-generation matrix and $R_j=\sum_ik_{ij}$ the lifetime number of offspring of an individual starting on patch $j$. Patch $j$ is a **source** if $R_j>1$ and a **sink** if $R_j<1$. In the block form of $V$ below, $0\le k\le n-1$, $V_{11}$ is the upper-left $k\times k$ block, $V_{21}$ is the $(n-k)\times k$ block below it, and $D=\operatorname{diag}(d_{k+1},\dots,d_n)$ is the diagonal matrix with entries $d_{k+1},\dots,d_n$.

**Lemma.** Suppose $V=\begin{pmatrix}V_{11}&0\\V_{21}&D\end{pmatrix}$ with $D=\operatorname{diag}(d_{k+1},\dots,d_n)>0$, i.e. individuals on patches $k+1,\dots,n$ do not migrate as adults (sedentary adults with dispersing larvae). Then $\lambda_j>0\iff R_j>1$ for $j>k$.

## Expansion

When adults do not move, $V$ is diagonal on the sedentary block and $\lambda_j=\mathbf 1^{\mathsf T}(K-I)Ve_j=d_j(R_j-1)$, which gives the sign equivalence. Here $\mathbf 1$ is the vector of ones, $I$ is the identity matrix, and $e_j$ is the $j$th unit vector.

## Sources

- Peter D. Harrington, Mark A. Lewis, P. van den Driessche, "A framework for studying transients in marine metapopulations", arXiv:2103.09747 (2021), Section 5 (lemma relating $\lambda_j$ and $R_j$), <https://doi.org/10.48550/arXiv.2103.09747>.
