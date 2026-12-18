# Sample complexity of learning Mahalanobis distance metrics

Learning a Mahalanobis metric from labeled pairs needs a number of samples growing linearly with the representation dimension in the worst case, while norm regularization adapts the sample complexity to an intrinsic metric learning complexity.

**Theorem (Verma–Branson).** Let $\mathcal D$ be a distribution on $\mathbb R^D\times\{0,1\}$ with $\|x\|\le B$ almost surely, and let $\mathcal M=\{M\in\mathbb R^{D\times D}:\sigma_{\max}(M)=1\}$. Form a paired sample $S_m=\{(z_{1,i},z_{2,i})\}_{i=1}^m$ from $2m$ i.i.d. draws, write $\rho_M(x_1,x_2)=\|M(x_1-x_2)\|_2^2$ for the squared weighted distance, and for a distance-based loss $\phi^\lambda(\rho,Y)$, $\lambda$-Lipschitz in its first argument, with $Y=\mathbf 1\{y_1=y_2\}$, normalize the loss by its value at zero distance, $\bar\phi^\lambda(\rho,Y)=\phi^\lambda(\rho,Y)-\phi^\lambda(0,Y)$, and define $\mathrm{err}^\lambda_{\mathrm{dist}}(M,\mathcal D)=\mathbb E\,\bar\phi^\lambda(\rho_M(x_1,x_2),Y)$ and its empirical version. Subtracting the $M$-independent baseline $\phi^\lambda(0,Y)$ changes neither the empirical minimizer nor any excess risk, and gives $|\bar\phi^\lambda(\rho_M,Y)|\le4\lambda B^2$, since $\rho_M\le\|x_1-x_2\|^2\le4B^2$.

1. (upper bound) For every $\delta\in(0,1)$, with probability at least $1-\delta$, $\sup_{M\in\mathcal M}|\mathrm{err}^\lambda_{\mathrm{dist}}(M,\mathcal D)-\mathrm{err}^\lambda_{\mathrm{dist}}(M,S_m)|\le O\big(\lambda B^2\sqrt{D\ln(2/\delta)/m}\big)$, so the empirical minimizer has excess risk of that order.
2. (lower bound, stated for excess risk, which is unaffected by the normalization) For the threshold loss $\phi^\lambda_{L,U}(\rho,Y)=\min\{1,\lambda[\rho-U]_+\}$ if $Y=1$ and $\min\{1,\lambda[L-\rho]_+\}$ otherwise: there exist $\lambda\ge0$ and $0\le U<L$ such that for every algorithm $A$ returning an empirical risk minimizer in $\mathcal M$ and all $0<\epsilon,\delta<1/64$, there is a bounded distribution $\mathcal D$ (depending on $A$, $\epsilon$, $\delta$) such that if $m\le\frac{D+1}{512\epsilon^2}$ then $\mathbb P_{S_m}\big(\mathrm{err}^\lambda_{\mathrm{dist}}(A(S_m),\mathcal D)-\mathrm{err}^\lambda_{\mathrm{dist}}(M^*,\mathcal D)>\epsilon\big)>\delta$.
3. (adaptivity) For nested classes $\mathcal M^d=\{M:\|M^\top M\|_F^2\le d\}$ and a prior $(\mu_d)$ with $\sum_d\mu_d=1$, with probability at least $1-\delta$ simultaneously for all $d$ and $M\in\mathcal M^d$ the deviation is $O\big(B^2\lambda\sqrt{d\ln(2/(\delta\mu_d))/m}\big)$; the penalized minimizer $\arg\min_M\big(\mathrm{err}^\lambda_{\mathrm{dist}}(M,S_m)+\mathrm{pen}(M)\big)$ with $\mathrm{pen}(M)=c\,B^2\lambda\sqrt{d_M\ln(2/(\delta\mu_{d_M}))/m}$, $d_M=\lceil\|M^\top M\|_F^2\rceil$, matching the simultaneous deviation bound, attains excess risk $O(\epsilon)$ once $m\ge\Omega\big(d(B^2\lambda)^2\ln(2/(\delta\mu_d))/\epsilon^2\big)$ for data whose metric learning complexity is at most $d$.

## Expansion

Upper bound: the normalized loss is $\lambda$-Lipschitz in $\rho$, vanishes at $\rho=0$ and is bounded by $4\lambda B^2$, so label-only offsets (such as a loss depending on $Y$ alone, which would otherwise contribute a fluctuation of order $m^{-1/2}$ not controlled by $\lambda$) are removed; bound the covering numbers of $\mathcal M$ in spectral norm, transfer them to the loss class through the Lipschitz property and $\|x\|\le B$, and apply a uniform deviation bound with a union over the cover. Lower bound: for the threshold loss, reduce metric learning on a simplex configuration of $D+1$ points to estimating many biased coins, so that fewer than order $D/\epsilon^2$ pairs leave a constant probability of excess risk above $\epsilon$; the distribution is chosen after the algorithm. Adaptivity: bound the Rademacher complexity of the loss class over $\{\|M^\top M\|_F^2\le d\}$ directly, writing $\rho_M(x_1,x_2)=\langle M^\top M,(x_1-x_2)(x_1-x_2)^\top\rangle$ and using the Frobenius-norm constraint and contraction, which gives a $D$-free term of order $B^2\lambda\sqrt{d/m}$; then take a weighted union bound over $d$ with weights $\mu_d$, and choose the penalty equal to the resulting deviation term so that the penalized minimizer is compared with the best class.

## Depends on

- [Objective](../../supervised-learning/pairwise-metric-learning/objective.md)

## Proof depends on

- [Objective](../../supervised-learning/pairwise-metric-learning/objective.md)

## Sources

- N. Verma and K. Branson, *Sample complexity of learning Mahalanobis distance metrics*, Advances in Neural Information Processing Systems 28 (2015), main results on distance-based error (upper bound, lower bound and norm-regularized adaptivity). [https://proceedings.neurips.cc/paper_files/paper/2015/hash/81c8727c62e800be708dbf37c4695dff-Abstract.html](https://proceedings.neurips.cc/paper_files/paper/2015/hash/81c8727c62e800be708dbf37c4695dff-Abstract.html)
