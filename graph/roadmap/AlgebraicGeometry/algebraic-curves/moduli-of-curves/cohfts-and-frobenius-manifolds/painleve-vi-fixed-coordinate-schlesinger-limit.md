# Fixed-coordinate Schlesinger limit as two poles coalesce

**Lemma (Dubrovin–Mazzocco, Lemma 2.5).** Consider the rank-two Schlesinger deformation in the spectral coordinate $z$,

$$
\frac{dY}{dz}=\left(\frac{A_0(x)}{z}+\frac{A_x(x)}{z-x}+\frac{A_1(x)}{z-1}\right)Y,
$$

with nilpotent residues and residue at infinity $A_\infty=\operatorname{diag}(\mu,-\mu)$, where $2\mu\notin\mathbb Z$. Let $A_0^0,A_x^0,A_1^0$ be constant nilpotent matrices with $\Lambda=A_0^0+A_x^0$, $A_1^0=-A_\infty-\Lambda$, and eigenvalues $\pm\sigma/2$ for $\Lambda$, where $0<\sigma<1$. On a sector at $x=0$, fix a branch of $\log x$ and assume the following estimates in a matrix norm for some $\sigma<\sigma'<1$:

$$
\begin{aligned}
A_1(x)-A_1^0 &= O(|x|^{1-\sigma'}),\\
x^{-\Lambda}(A_1(x)-A_1^0)x^\Lambda &= O(|x|^{1-\sigma'}),\\
x^{-\Lambda}A_j(x)x^\Lambda-A_j^0 &= O(|x|^{1-\sigma'}) \qquad (j\in\{0,x\}).
\end{aligned}
$$

Matrix powers are $s^B=\exp(B\log s)$ on the chosen logarithm branches. Let $Y_\infty(z,x)$ be the fundamental matrix with Frobenius normalization $(I+O(z^{-1}))z^{-A_\infty}$ at infinity, where $I$ is the identity matrix. For fixed $z$ away from neighborhoods of the poles and on the chosen continuation branch, $Y_\infty(z,x)$ tends as $x\to0$ to a fundamental matrix $\widehat Y(z)$ satisfying

$$
\frac{d\widehat Y}{dz}=\left(\frac{\Lambda}{z}+\frac{A_1^0}{z-1}\right)\widehat Y.
$$

The limiting matrix has the same normalization at infinity. Near zero it has the form

$$
\widehat Y(z)=(I+O(z))z^\Lambda\widehat C_0,
$$

where the constant connection matrix $\widehat C_0$ relates the solution normalized at infinity to the local solution normalized at zero.

## Sources

- B. Dubrovin and M. Mazzocco, *Monodromy of certain Painlevé-VI transcendents and reflection groups*, Invent. Math. 141 (2000), 55–147, [doi:10.1007/PL00005790](https://doi.org/10.1007/PL00005790). [arXiv:math/9806056v1](https://arxiv.org/pdf/math/9806056), p. 48, equation (2.2); p. 52, equations (2.16)–(2.17); p. 61, §2.2, Lemma 2.5 and equation (2.48).
