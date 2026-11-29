# Representer theorem for relaxed positive semidefinite metric learning

**Problem (Eqs. 8–9).** Genes are vectors $x_1,\dots,x_N\in\mathbb{R}^p$. A training set $\mathcal{T}=\mathcal{I}\cup\mathcal{N}$ of gene pairs is split into interacting pairs $\mathcal{I}$ (edges of a known network) and non-interacting pairs $\mathcal{N}$. For a symmetric positive semidefinite matrix $M\succeq0$ let $d_M(x,x')=(x-x')^\top M(x-x')$. Solve

$$\min_{\gamma,M,\zeta}\ \|M\|_{\mathrm{Fro}}^2+C\sum_{(i,j)\in\mathcal{T}}\zeta_{ij}$$

subject to $\zeta_{ij}\ge0$, $d_M(x_i,x_j)\le\gamma-1+\zeta_{ij}$ for $(i,j)\in\mathcal{I}$, $d_M(x_i,x_j)\ge\gamma+1-\zeta_{ij}$ for $(i,j)\in\mathcal{N}$, and $M\succeq0$.

**Theorem (relaxed problem).** Drop the constraint $M\succeq0$, so that $M$ ranges over all symmetric matrices. Then every solution matrix can be written as

$$M=\sum_{(i,j)\in\mathcal{T}}\alpha_{ij}\,(x_i-x_j)(x_i-x_j)^\top,\qquad \alpha_{ij}\in\mathbb{R}.$$

**With the constraint the representation fails.** The source's Theorem 1 states "The solution of (8–9) can be expanded as" this sum, with $M\succeq0$ kept. That is false. Take $x_1=(0,0)$, $x_2=(1,0)$, $x_3=(1,1)$ in $\mathbb{R}^2$, $\mathcal{N}=\{(1,2)\}$, $\mathcal{I}=\{(1,3)\}$ and $C\ge6$. Subtracting the two margin constraints gives $2M_{12}+M_{22}\le-2+\zeta_{12}+\zeta_{13}$. A matrix in the span of $e_1e_1^\top$ and $(1,1)(1,1)^\top$ has $M_{12}=M_{22}$, and if it is also positive semidefinite then $M_{22}\ge0$, so $\zeta_{12}+\zeta_{13}\ge2$ and the objective is at least $2C\ge12$. The positive semidefinite matrix with $M_{12}=-1.45$, $M_{22}=0.9$, $M_{11}=1.45^2/0.9$, together with $\gamma=M_{11}-1$ and zero slacks, is feasible with objective below $10.5$. The solution, unique because the objective is strictly convex in $M$ and the feasible set is convex, therefore lies outside the span. The step of the source's proof that fails is "$M_\perp v_S=0$": being Frobenius-orthogonal to every $D_{ij}$ does not make $M_\perp$ vanish on the span of the $u_{ij}$ (here $M_\perp=e_1e_2^\top+e_2e_1^\top$ is orthogonal to $e_1e_1^\top$ but sends $e_1$ to $e_2$). The page keeps only the relaxed statement, which the source names in its proof: "if the constraint on M was not present, then Theorem 1 would be exactly the representer theorem".

## Expansion

Write $u_{ij}=x_i-x_j$ and $D_{ij}=u_{ij}u_{ij}^\top$, so $d_M(x_i,x_j)=\langle M,D_{ij}\rangle_{\mathrm{Fro}}$. Decompose $M=M_S+M_\perp$ with $M_S$ in the span of the $D_{ij}$ and $M_\perp$ Frobenius-orthogonal to all of them. The constraints see $M$ only through the numbers $\langle M,D_{ij}\rangle_{\mathrm{Fro}}=\langle M_S,D_{ij}\rangle_{\mathrm{Fro}}$, so $(\gamma,M_S,\zeta)$ is feasible whenever $(\gamma,M,\zeta)$ is, and $\|M\|_{\mathrm{Fro}}^2=\|M_S\|_{\mathrm{Fro}}^2+\|M_\perp\|_{\mathrm{Fro}}^2$. A solution with $M_\perp\ne0$ could therefore be strictly improved, so every solution has $M_\perp=0$. Eliminating the slacks with the hinge loss shows that the relaxed problem is a soft-margin SVM in the space of symmetric matrices with the Frobenius inner product, and the argument is the representer theorem for it.

## Sources

- J.-P. Vert, J. Qiu, W. S. Noble, "A new pairwise kernel for biological network inference with support vector machines", BMC Bioinformatics 8 (Suppl 10) (2007) S8. <https://doi.org/10.1186/1471-2105-8-S10-S8>, PMCID PMC2230501. Section "Distance metric learning", Eqs. (8)–(9), Theorem 1 and its proof.
