# Moment polynomial for the determinant-weighted Gaussian variance

**Lemma (Bennett–Carbery–Tao, Section 4, (30)–(34)).** For integers $d,n\geq1$, there is a polynomial $S$, depending only on $d$ and $n$, in $n$ count variables and the entries of $n$ families of joint moment tensors of orders $1,\ldots,2d+2$. It satisfies the identity below for all compactly supported joint laws of $(B_j,w_j)$, $1\leq j\leq n$, with $B_j$ a real symmetric positive-semidefinite $d\times d$ matrix and $w_j\in\mathbb R^d$, and for all tuples $r=(r_1,\ldots,r_n)$ of positive integers.

Let $(B_{j,k},w_{j,k})$, $1\leq j\leq n$ and $1\leq k\leq r_j$, be independent draws from the respective laws. Set

$$
A_*=\sum_{j,k}B_{j,k}^2,\qquad u=\sum_{j,k}B_{j,k}w_{j,k}.
$$

Let $\mathcal M(B,w)$ collect the tensors $\mathbb E[(B_j,w_j)^{\otimes m}]$ for $1\leq j\leq n$ and $1\leq m\leq 2d+2$, treating the matrix entries and vector coordinates as one vector. Then

$$
\mathbb E\!\left[\det(A_*)\sum_{j,k}\|w_{j,k}\|^2-\langle\operatorname{adj}(A_*)u,u\rangle\right]=S\bigl(r;\mathcal M(B,w)\bigr).
$$

Here $\operatorname{adj}$ is the adjugate. Each term of the moment expansion has total degree two in the vector coordinates, counted inside the moments. For fixed laws, the polynomial $p\mapsto S(p;\mathcal M(B,w))$ is uniquely determined by its values on the positive integer grid, and it can be evaluated at real weights $p\in\mathbb R^n$.

When $A_*$ is positive definite and $w_{j,k}=B_{j,k}(v_{j,k}-v_0)$ for velocities $v_{j,k}\in\mathbb R^d$ and a common vector $v_0\in\mathbb R^d$, the expression inside the expectation is $\det(A_*)$ times the weighted variance $\sum_{j,k}\langle B_{j,k}^2 v_{j,k},v_{j,k}\rangle-\langle A_*\bar v,\bar v\rangle$, where $\bar v=A_*^{-1}\sum_{j,k}B_{j,k}^2 v_{j,k}$. Its value does not depend on $v_0$.

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Section 4, proof of Proposition 4.1, pp. 280–281, (30) and (32)–(34). [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
