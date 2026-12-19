# Nonnegativity of the centered perturbed Gaussian variance polynomial

**Lemma (Bennett–Carbery–Tao, Section 4, (36)–(38) and the centering argument after Lemma 4.4).** Let $d,n\geq1$ be integers, let $p=(p_1,\ldots,p_n)\in(0,\infty)^n$, and let $M_1,\ldots,M_n$ be real symmetric positive-semidefinite $d\times d$ matrices. Set $M_*=\sum_{j=1}^n p_jM_j$ and assume that $M_*$ and each $M_*-M_j$ are positive definite. Write $H_j=M_j^{1/2}$. Let $\varepsilon>0$. For each $1\leq j\leq n$, let $(B_j,v_j)$ have a compactly supported joint law with $B_j$ real symmetric positive semidefinite, $v_j\in\mathbb R^d$, and $\|B_j-H_j\|\leq\varepsilon$ in operator norm on the support. For sufficiently small $\varepsilon$, depending only on $p$ and the $M_j$, the common center

$$
v_0=\left(\sum_{j=1}^n p_jH_j\mathbb E[B_j]\right)^{-1}\sum_{j=1}^n p_jH_j\mathbb E[B_jv_j]
$$

is well defined. With $w_j=B_j(v_j-v_0)$, the determinant-weighted variance moment polynomial satisfies $S(p;\mathcal M(B,w))\geq0$.

The matrix inverted in the center formula is close to $M_*$. The choice of $v_0$ makes $\sum_{j=1}^n p_jH_j\mathbb E[w_j]=0$, eliminating the negative squared norm in the frozen-matrix formula. The strict gaps give a positive lower bound for $I-H_jM_*^{-1}H_j$ as a quadratic form, where $I$ is the identity matrix on $\mathbb R^d$. The remaining mean and centered second-moment terms therefore bound a positive constant times $\sum_{j=1}^n\mathbb E\|w_j\|^2$ from below. Replacing the constant matrices $H_j$ by $B_j$ changes the polynomial by at most a constant times $\varepsilon\sum_{j=1}^n\mathbb E\|w_j\|^2$: each moment term is quadratic in the vector coordinates, so its perturbation is controlled by the operator norm bound and Cauchy–Schwarz. For sufficiently small $\varepsilon$, the frozen-matrix lower bound absorbs this error.

## Depends on

- [Moment polynomial for the determinant-weighted Gaussian variance](determinant-weighted-gaussian-variance-moment-polynomial.md)

## Proof depends on

- [Frozen-matrix formula for the Gaussian variance moment polynomial](frozen-matrix-gaussian-variance-moment-identity.md)

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Section 4, Proposition 4.1, pp. 276–277, (23), and its proof, pp. 282–284, (36)–(38) and the choice of $v_0$ after Lemma 4.4. [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
