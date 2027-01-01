# Liu-Wong-Kong theorem: covariance structure of the two-block Gibbs sampler

For the two-block Gibbs sampler, autocovariances are iterated conditional variances, so they are nonnegative and nonincreasing, and the convergence rate equals the squared maximal correlation of the two blocks.

**Theorem (Liu–Wong–Kong).** Let $(x,y)$ have joint law $\pi$ on a product of measurable spaces, and consider the two-block Gibbs sampler $x^{(0)}\to y^{(1)}\to x^{(1)}\to y^{(2)}\to\cdots$, drawing $y^{(k)}\sim\pi(y\mid x^{(k-1)})$ and $x^{(k)}\sim\pi(x\mid y^{(k)})$, started in stationarity. Let $F:L^2(\pi_x)\to L^2(\pi_y)$, $Fh=E[h(x)\mid y]$, with adjoint $F^*g=E[g(y)\mid x]$, and for $h\in L^2(\pi_x)$ let $\bar h=h-\pi_x(h)$. For every $n\ge1$,

$$
\operatorname{Cov}\bigl(h(x^{(0)}),h(x^{(n)})\bigr)=\langle\bar h,(F^*F)^n\bar h\rangle_{\pi_x}=\begin{cases}\|(F^*F)^m\bar h\|^2_{\pi_x},&n=2m,\\ \|F(F^*F)^m\bar h\|^2_{\pi_y},&n=2m+1,\end{cases}
$$

which is the variance of $n$ nested conditional expectations of $h(x)$, alternately given $y$ and given $x$, the innermost given $y$. In particular the autocovariances are nonnegative and nonincreasing in $n$. Define the maximal correlation

$$
\gamma=\sup\bigl\{\operatorname{Corr}(a(x),b(y)):\ a\in L^2(\pi_x),\ b\in L^2(\pi_y)\text{ nonconstant}\bigr\},
$$

with $\gamma=0$ if $x$ or $y$ is almost surely constant. Then $F^*F$ has norm $\gamma^2$ on mean-zero functions in $L^2(\pi_x)$, and if $\gamma<1$ the $x$-chain converges geometrically in $L^2(\pi_x)$ at rate $\gamma^2$. Finally, $\operatorname{Cov}\bigl(E[h\mid y^{(i)}],E[h\mid y^{(j)}]\bigr)=\operatorname{Cov}\bigl(h(x^{(0)}),h(x^{(|i-j|+1)})\bigr)$, so for every $n$

$$
\operatorname{Var}\Bigl(\frac1n\sum_{k=1}^nE\bigl[h(x)\mid y^{(k)}\bigr]\Bigr)\le\operatorname{Var}\Bigl(\frac1n\sum_{k=1}^nh(x^{(k)})\Bigr).
$$

For a standardized bivariate Gaussian pair with correlation $r$ and $h(x)=x$, $F^*F$ multiplies $x$ by $r^2$, so the lag-$n$ autocovariance is $r^{2n}$. When $\gamma=1$ nothing is claimed about geometric convergence or finiteness of asymptotic variances.

## Expansion

Note that the $x$-marginal kernel is $F^*F$ and that the chain $(y^{(k)})_k$ is stationary with kernel $FF^*$; the sequence $E[h\mid y^{(k)}]=F\bar h(y^{(k)})+\pi_x(h)$ is a function of this chain. Derive the autocovariance identity from stationarity and the tower property, and split $(F^*F)^n$ into two halves to obtain the even and odd norm forms, which show nonnegativity; monotonicity follows from $\|F\|\le1$. Identify $\|F\|$ on mean-zero functions with $\gamma$ from the variational definition, so $\|F^*F\|=\gamma^2$. For the Rao–Blackwell comparison, compute $\langle F\bar h,(FF^*)^kF\bar h\rangle=\langle\bar h,(F^*F)^{k+1}\bar h\rangle$, expand both variances as double sums of covariances and compare them term by term using monotonicity.

## Depends on

- [Gibbs sampling leaves the target stationary](../../markov-chain-monte-carlo/invariant-gibbs-kernel.md)

## Proof depends on

- [Gibbs sampling leaves the target stationary](../../markov-chain-monte-carlo/invariant-gibbs-kernel.md)
- [Detailed balance for a Gibbs update](../../markov-chain-monte-carlo/gibbs-detailed-balance.md)

## Sources

- J. S. Liu, W. H. Wong and A. Kong, *Covariance structure of the Gibbs sampler with applications to the comparisons of estimators and augmentation schemes*, Biometrika 81(1) (1994), 27–40, <https://doi.org/10.1093/biomet/81.1.27>.
