# Rescaled Schlesinger limit near the coalescing poles

**Lemma (Dubrovin–Mazzocco, Lemma 2.6).** Consider a rank-two Schlesinger deformation with nilpotent residues $A_0(x),A_x(x),A_1(x)$ at $z=0,x,1$, respectively, and residue at infinity $A_\infty=\operatorname{diag}(\mu,-\mu)$ with $2\mu\notin\mathbb Z$. Suppose $A_0^0,A_x^0,A_1^0$ are constant nilpotent matrices with $\Lambda=A_0^0+A_x^0$, $A_1^0=-A_\infty-\Lambda$, and eigenvalues $\pm\sigma/2$ for $\Lambda$, where $0<\sigma<1$. On a sector at $x=0$, fix a branch of $\log x$ and assume the following estimates in a matrix norm for some $\sigma<\sigma'<1$:

$$
\begin{aligned}
A_1(x)-A_1^0 &= O(|x|^{1-\sigma'}),\\
x^{-\Lambda}(A_1(x)-A_1^0)x^\Lambda &= O(|x|^{1-\sigma'}),\\
x^{-\Lambda}A_j(x)x^\Lambda-A_j^0 &= O(|x|^{1-\sigma'}) \qquad (j\in\{0,x\}).
\end{aligned}
$$

Let $Y_\infty(z,x)$ be the fundamental matrix of the Fuchsian system

$$
\frac{dY_\infty}{dz}=\left(\frac{A_0(x)}{z}+\frac{A_x(x)}{z-x}+\frac{A_1(x)}{z-1}\right)Y_\infty
$$

with Frobenius normalization $(I+O(z^{-1}))z^{-A_\infty}$ at infinity, where $I$ is the identity matrix. Let $\widehat C_0$ be the constant connection matrix in the local expansion $(I+O(z))z^\Lambda\widehat C_0$ at zero of the [fixed-coordinate limit](painleve-vi-fixed-coordinate-schlesinger-limit.md) of $Y_\infty$. Use compatible branches for continuation and for matrix powers $s^B=\exp(B\log s)$.

In the rescaled coordinate $w=z/x$, for fixed $w$ away from neighborhoods of $0,1,\infty$ on the chosen branch, the limit is

$$
\lim_{x\to0}x^{-\Lambda}Y_\infty(xw,x)=\widetilde Y(w)\widehat C_0,
$$

where $\widetilde Y$ is the fundamental matrix specified by the equation and its Frobenius normalization at infinity:

$$
\frac{d\widetilde Y}{dw}=\left(\frac{A_0^0}{w}+\frac{A_x^0}{w-1}\right)\widetilde Y,
\qquad
\widetilde Y(w)=(I+O(w^{-1}))w^\Lambda\quad\text{as }w\to\infty.
$$

## Depends on

- [Fixed-coordinate Schlesinger limit as two poles coalesce](painleve-vi-fixed-coordinate-schlesinger-limit.md)

## Sources

- B. Dubrovin and M. Mazzocco, *Monodromy of certain Painlevé-VI transcendents and reflection groups*, Invent. Math. 141 (2000), 55–147, [doi:10.1007/PL00005790](https://doi.org/10.1007/PL00005790). [arXiv:math/9806056v1](https://arxiv.org/pdf/math/9806056), p. 48, equation (2.2); p. 52, equations (2.16)–(2.17); pp. 61–62, §2.2, equation (2.48) and Lemma 2.6.
