# Leslie growth-factor sensitivity to an age-specific survival probability

Let $n\ge 2$ be an integer, and let $A$ be the $n\times n$ Leslie projection matrix for age classes $1,\ldots,n$. Its first row consists of fertilities $F_j\ge 0$ for $1\le j\le n$, its entries $A_{j+1,j}=p_j\in[0,1]$ are the probabilities of surviving from class $j$ to class $j+1$ for $1\le j<n$, and its other entries are zero. Suppose its spectral radius $\lambda>0$ is an algebraically simple eigenvalue. Let $w$ and $v$ be nonzero right and left eigenvectors, respectively, so that $Aw=\lambda w$, $v^{\mathsf T}A=\lambda v^{\mathsf T}$, and $v^{\mathsf T}w\ne 0$. For $1\le i<n$, vary only $p_i$ and differentiate the local eigenvalue branch through $\lambda$. At $p_i=0$ or $p_i=1$, the branch is understood via the same single-entry variation over the reals. Then

$$\frac{\partial\lambda}{\partial p_i}=\frac{v_{i+1}w_i}{v^{\mathsf T}w}.$$

Here $\lambda$ is the growth factor per projection step.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Caswell, Sensitivity Analysis: Matrix Methods in Demography and Ecology, Springer (2019), doi:10.1007/978-3-030-10534-1, Sec. 3.3, eqs. (3.27)–(3.33), pp. 36–37, and Sec. 3.3.1, eq. (3.34), pp. 37–38.
