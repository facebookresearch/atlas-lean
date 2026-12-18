# Siegel’s fundamental domain in Pazuki’s normalization

Let $g$ be a positive integer. The Siegel upper half space $\mathfrak S_g$ consists of the symmetric complex $g\times g$ matrices $\tau=X+iY$ with $Y$ positive definite, where $X$ and $Y$ are the real and imaginary parts. Let $I_g$ be the $g\times g$ identity matrix and set $J_g=\begin{pmatrix}0&I_g\\-I_g&0\end{pmatrix}$. The integral symplectic group $\operatorname{Sp}_{2g}(\mathbb Z)$ consists of the invertible integer matrices $\gamma$ satisfying $\gamma^{\mathsf T}J_g\gamma=J_g$, where $\mathsf T$ denotes transpose. Writing $\gamma=\begin{pmatrix}A&B\\C&D\end{pmatrix}$ in $g\times g$ blocks, its action is $\gamma\cdot\tau=(A\tau+B)(C\tau+D)^{-1}$.

Siegel’s fundamental domain $\mathfrak F_g$ in this normalization consists of the matrices $\tau\in\mathfrak S_g$ satisfying all of the following:

1. For every $\gamma\in\operatorname{Sp}_{2g}(\mathbb Z)$, one has $\det(\operatorname{Im}(\gamma\cdot\tau))\leq\det Y$.
2. For every $1\leq i,j\leq g$, one has $|X_{ij}|\leq 1/2$.
3. For each $1\leq k\leq g$ and each integer column vector $v=(v_1,\ldots,v_g)^{\mathsf T}$ with $\gcd(|v_k|,\ldots,|v_g|)=1$, one has $v^{\mathsf T}Yv\geq Y_{kk}$. In addition, $Y_{k,k+1}\geq 0$ for every $1\leq k<g$.

## Depends on

None.

## Proof depends on

None.

## Sources

- F. Pazuki, “Theta height and Faltings height,” Bull. Soc. Math. France 140 (2012), 19–49, doi:10.24033/bsmf.2623, §2.1, conditions S.1–S.3 (arXiv:0907.1458v2, pp. 5–6).
