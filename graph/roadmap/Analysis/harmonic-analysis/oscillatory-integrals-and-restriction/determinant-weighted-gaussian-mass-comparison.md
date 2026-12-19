# Comparison of determinant-weighted and ordinary Gaussian mixture mass

**Lemma (Bennett–Carbery–Tao, Section 4, (25)–(29)).** Let $d,n\geq1$ be integers and let $M_1,\ldots,M_n$ be real symmetric positive-semidefinite $d\times d$ matrices. Set $L=d$. There is a polynomial $P$ in $n$ weight variables and the entries of the moment tensors of orders $1,\ldots,L$ for each of the $n$ matrix families. Its coefficients depend only on $d,n$ and the reference matrices, and it vanishes when all moment variables are zero. The same $P$ works for all weights, perturbation bounds, measures, and points in the following identities.

For any $\varepsilon>0$, let $f_j$ be perturbed Gaussian mixtures with reference matrices $M_j$, perturbation bound $\varepsilon$, and nonzero measures $\mu_j$, for $1\leq j\leq n$. At each $(t,x)\in[0,\infty)\times\mathbb R^d$, let $\mathbb E$ denote expectation under the respective probability laws of $(A_j,v_j)$ given by

$$
\frac{e^{-\pi\langle A_j(x-tv_j),x-tv_j\rangle}}{f_j(t,x)}\,d\mu_j(A_j,v_j).
$$

Write $R_j=M_j-A_j$, and let $\mathcal R(t,x)$ collect the tensors $\mathbb E[R_j^{\otimes m}]$ for $1\leq j\leq n$ and $1\leq m\leq L$. For each tuple $r=(r_1,\ldots,r_n)$ of positive integers, let $A_{j,k}$ be the matrix component of the $k$th draw from the $j$th law, with $1\leq k\leq r_j$ and all draws independent. Then

$$
\mathbb E\!\left[\det\left(\sum_{j=1}^n\sum_{k=1}^{r_j} A_{j,k}\right)\right]
=\det\left(\sum_{j=1}^n r_jM_j\right)+P(r,\mathcal R(t,x)).
$$

Fix positive real weights $p=(p_1,\ldots,p_n)\in(0,\infty)^n$ such that $M_*=\sum_{j=1}^n p_jM_j$ is positive definite. There are constants $\varepsilon_0>0$ and $C>0$ depending only on $p$ and the reference matrices such that, whenever $0<\varepsilon\leq\varepsilon_0$, the integrals

$$
\begin{aligned}
Q_p(t)&=\int_{\mathbb R^d}\prod_{j=1}^n f_j(t,x)^{p_j}\,dx,\\
\widetilde Q_p(t)&=\int_{\mathbb R^d}\bigl[\det(M_*)+P(p,\mathcal R(t,x))\bigr]\prod_{j=1}^n f_j(t,x)^{p_j}\,dx
\end{aligned}
$$

are absolutely convergent for every $t\geq0$ and satisfy

$$
\bigl|\widetilde Q_p(t)-\det(M_*)Q_p(t)\bigr|\leq C\varepsilon Q_p(t).
$$

The square-root perturbation bound gives $\|A_j-M_j\|=O(\varepsilon)$ uniformly on the support, as in (25)–(26). For each fixed $t$, compact support bounds $t^2\langle A_jv_j,v_j\rangle$ on the support of $\mu_j$. By positive semidefiniteness,

$$
\langle A_j(x-tv_j),x-tv_j\rangle\geq \tfrac12\langle A_jx,x\rangle-t^2\langle A_jv_j,v_j\rangle.
$$

Using the lower bound $\langle A_jx,x\rangle\geq\langle M_jx,x\rangle-O(\varepsilon)\|x\|^2$ in each mixture and multiplying with weights $p_j$ gives Gaussian decay of $\prod_j f_j(t,x)^{p_j}$, because $M_*$ is positive definite and $\varepsilon$ is sufficiently small. Since every term of $P$ contains at least one moment factor, its value at fixed $p$ is $O(\varepsilon)$ uniformly in $(t,x)$. This bounded factor gives absolute convergence of the weighted integral as well, and integrating the pointwise error gives the comparison.

## Depends on

- [Perturbed Gaussian mixtures](perturbed-gaussian-mixtures.md)

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Section 4, proof of Proposition 4.1, pp. 278–280, (25)–(29) and the real-weight definition following (29). [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
