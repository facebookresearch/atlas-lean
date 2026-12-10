# Factorized CP regularizer and its gradient

This page concerns the Cartesian-product-graph regularizer of a CP completion model for spatial transcriptomes, and its gradient with respect to the gene factor matrix. It asks how both can be computed from the small factor matrices and the factor graphs alone, and at what cost.

**Setting.** Spatial transcriptomics data form a tensor $\mathcal{T} \in \mathbb{R}^{n_p \times n_y \times n_x}_{\ge 0}$ (genes $\times$ array rows $\times$ array columns), observed only where the binary mask $\mathcal{M} \in \{0,1\}^{n_p \times n_y \times n_x}$ equals $1$. Gene relations are given by a protein–protein interaction graph $G_p$, and spatial adjacency by path graphs $G_y$, $G_x$ along the two array axes. For $i \in \{p, y, x\}$ the undirected graph $G_i = (V_i, E_i)$ has $n_i$ vertices and $|E_i|$ edges, and $W_i$ (symmetric), $D_i$ (diagonal, with the row sums of $W_i$) and $L_i = D_i - W_i$ are its adjacency, degree and Laplacian matrices. The Laplacian of the Cartesian product graph $G_{(x,y,p)}$ of the three graphs is the Kronecker sum

$$L_{(x,y,p)} = L_x \oplus L_y \oplus L_p = L_x \otimes I_{n_y} \otimes I_{n_p} + I_{n_x} \otimes L_y \otimes I_{n_p} + I_{n_x} \otimes I_{n_y} \otimes L_p ,$$

an $n_x n_y n_p \times n_x n_y n_p$ matrix. Here $\otimes$ is the Kronecker product and $I_n$ is the $n \times n$ identity matrix. For a tensor $\mathcal X \in \mathbb{R}^{n_p \times n_y \times n_x}$, the vector $\operatorname{vec}(\mathcal X) \in \mathbb{R}^{n_x n_y n_p}$ holds the entry $\mathcal X_{k,j,i}$ (gene $k$, row $j$, column $i$) in position $((i-1)n_y + (j-1))\,n_p + k$, which matches the order of the Kronecker factors above.

**Model.** With a rank-$r$ CP representation $\hat{\mathcal{T}} = [\![ A_p, A_y, A_x ]\!] = \sum_{s=1}^r a^{(s)}_p \circ a^{(s)}_y \circ a^{(s)}_x$ and nonnegative factors $A_i \in \mathbb{R}^{n_i \times r}_{\ge 0}$, where $r \ge 1$, $a^{(s)}_i$ is the $s$-th column of $A_i$ and $\circ$ is the vector outer product (so $\hat{\mathcal T}_{k,j,i} = \sum_{s=1}^r [A_p]_{ks}[A_y]_{js}[A_x]_{is}$), solve

$$\min_{A_p, A_y, A_x \ge 0} \ \frac12 \big\| \mathcal{M} \circledast (\mathcal{T} - \hat{\mathcal{T}}) \big\|_F^2 + \frac{\lambda}{2}\, \operatorname{vec}(\hat{\mathcal{T}})^\top L_{(x,y,p)}\, \operatorname{vec}(\hat{\mathcal{T}}), \qquad \lambda \ge 0 .$$

Here $\circledast$ is the element-wise (Hadamard) product of arrays of the same size, $\|\cdot\|_F$ is the Frobenius norm, and the data term is $J_1 = \frac12 \| \mathcal M \circledast (\mathcal T - \hat{\mathcal T}) \|_F^2$. The vector $\mathbf{1} \in \mathbb{R}^r$ is the all-ones vector, and $\partial J_2/\partial A_p$ is the $n_p \times r$ matrix of the partial derivatives of $J_2$ with respect to the entries of $A_p$.

**Cost.** Cost counts arithmetic operations, given the factors $A_p, A_y, A_x$, with each $L_i$ stored as a sparse matrix of at most $n_i + 2|E_i|$ nonzero entries; sums $\sum_i$ run over $i \in \{p, y, x\}$.

**Proposition.** With $\Phi_i = A_i^\top A_i$ and $\Theta_i = A_i^\top L_i A_i$,

$$\operatorname{vec}(\hat{\mathcal T})^\top L_{(x,y,p)} \operatorname{vec}(\hat{\mathcal T}) = \mathbf{1}^\top\big( \Theta_p \circledast \Phi_y \circledast \Phi_x + \Phi_p \circledast \Theta_y \circledast \Phi_x + \Phi_p \circledast \Phi_y \circledast \Theta_x \big)\mathbf{1},$$

so, with $J_2 := \frac12 \operatorname{vec}(\hat{\mathcal T})^\top L_{(x,y,p)} \operatorname{vec}(\hat{\mathcal T})$ and the objective $J = J_1 + \lambda J_2$ ($J_1$ the data term), the regularizer and its gradient $\partial J_2/\partial A_p = A_p(\Phi_x \circledast \Theta_y + \Phi_y \circledast \Theta_x) + L_p A_p (\Phi_x \circledast \Phi_y)$ cost $O\big(\sum_i (r^2 n_i + r\,|E_i|)\big)$ without forming the $n_p n_y n_x$-dimensional Laplacian.

## Expansion

The identity uses $\langle \hat{\mathcal T}, \hat{\mathcal T} \times_p L_p\rangle = \sum_{s,s'} (a^{(s)\top}_p L_p a^{(s')}_p)(a^{(s)\top}_y a^{(s')}_y)(a^{(s)\top}_x a^{(s')}_x)$ and its analogues for the other modes. Here $(\mathcal X \times_p L_p)_{k,j,i} = \sum_{k'} [L_p]_{kk'} \mathcal X_{k',j,i}$ is the mode-$p$ product and $\langle \mathcal X, \mathcal Y \rangle = \sum_{k,j,i} \mathcal X_{k,j,i} \mathcal Y_{k,j,i}$ is the entrywise inner product, so that $\operatorname{vec}(\hat{\mathcal T})^\top (I_{n_x} \otimes I_{n_y} \otimes L_p) \operatorname{vec}(\hat{\mathcal T}) = \langle \hat{\mathcal T}, \hat{\mathcal T} \times_p L_p\rangle$. Differentiating gives the gradient, because $L_p$, $\Phi_i$ and $\Theta_i$ are symmetric.

For the cost: the sparse products $L_i A_i$ take $O(r(n_i + |E_i|))$ operations, and $\Phi_i$ and $\Theta_i = A_i^\top (L_i A_i)$ take $O(r^2 n_i)$. The Hadamard products and the sum $\mathbf{1}^\top(\cdot)\mathbf{1}$ take $O(r^2)$, and the gradient adds the product of $A_p$ with an $r \times r$ matrix, $O(r^2 n_p)$, and reuses $L_p A_p$. Since $r \ge 1$, the total is $O\big(\sum_i (r^2 n_i + r\,|E_i|)\big)$. No step forms $L_{(x,y,p)}$ or the dense tensor $\hat{\mathcal T}$.

## Sources

- Z. Li, T. Song, J. Yong and R. Kuang, "Imputation of spatially-resolved transcriptomes by graph-regularized tensor completion", PLoS Computational Biology 17 (2021), e1008218, Materials and methods (Eqs. (7)–(10) and the complexity discussion of Algorithm 1), <https://doi.org/10.1371/journal.pcbi.1008218>, PMCID: PMC8055040.
