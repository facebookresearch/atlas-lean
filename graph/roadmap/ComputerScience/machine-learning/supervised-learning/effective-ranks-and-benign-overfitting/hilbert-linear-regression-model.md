# Hilbert-space linear regression with independent sub-Gaussian coordinates

Let $n$ be a positive integer. A regression model at sample size $n$ consists of a nonzero real separable Hilbert space $H$ and a square-integrable, centered pair $(x,y)$ in $H\times\mathbb R$. Write $\langle\cdot,\cdot\rangle$ and $\|\cdot\|$ for the inner product and norm of $H$. The covariance is $\Sigma u=\mathbb E[\langle x,u\rangle x]$ for $u\in H$, and the model specifies a parameter $\theta^*\in H$ minimizing $\mathbb E[(y-\langle x,\theta\rangle)^2]$ over $\theta\in H$.

List the positive eigenvalues $\lambda_j$ of $\Sigma$ in nonincreasing order with multiplicity, with corresponding orthonormal eigenvectors $v_j$. The index $j$ runs over the positive eigenvalues, starting at $1$. Require $x=\sum_j\sqrt{\lambda_j}z_jv_j$ almost surely, with convergence in $H$, where the real coordinates $z_j$ are independent and satisfy $\mathbb E[e^{s z_j}]\le e^{\sigma_x^2 s^2/2}$ for all $s\in\mathbb R$ and some fixed $\sigma_x>0$. For $\varepsilon=y-\langle x,\theta^*\rangle$, require $\mathbb E[\varepsilon^2\mid x]\ge\sigma^2$ almost surely for a fixed $\sigma^2\ge 0$, and $\mathbb E[e^{s\varepsilon}\mid x]\le e^{\sigma_y^2s^2/2}$ almost surely for each $s\in\mathbb R$ and a fixed $\sigma_y>0$.

Draw $n$ independent copies $(x_i,y_i)$ of $(x,y)$, indexed by $1\le i\le n$. For each fixed unit eigenvector $v$ of $\Sigma$, require that, with probability one over the training sample, the orthogonal projections of $x_1,\ldots,x_n$ onto $v^\perp=\{u\in H:\langle u,v\rangle=0\}$ span an $n$-dimensional space.

## Depends on

None.

## Proof depends on

None.

## Sources

- Peter L. Bartlett, Philip M. Long, Gábor Lugosi and Alexander Tsigler, "Benign Overfitting in Linear Regression", Proceedings of the National Academy of Sciences (2020), arXiv:1906.11300v3, Section 2, Definition 1, p. 4.
