# Affine short-rate model

An affine short-rate model drives the short rate by a Markov state vector whose risk-neutral drift and instantaneous covariance are affine in the state, with the short rate itself an affine function of the state. When bond prices are finite and the associated Riccati equations have solutions up to maturity, bond prices are exponential-affine in the state; finiteness is not automatic.

**Setting.** Let $0\le m\le n$ and $\mathcal{D}=\mathbb{R}_{\ge0}^m\times\mathbb{R}^{n-m}$. On a filtered probability space with pricing measure $\mathbb{Q}$ let $W$ be an $n$-dimensional Brownian motion.

**Definition (Affine short-rate model).** An affine short-rate model consists of parameters $b_0\in\mathbb{R}^n$, $B\in\mathbb{R}^{n\times n}$, symmetric matrices $a_0,a_1,\dots,a_n\in\mathbb{R}^{n\times n}$, $c\in\mathbb{R}$, $d\in\mathbb{R}^n$, and a $\mathcal{D}$-valued solution $X$ of

$$
\mathrm{d}X_t=(b_0+BX_t)\,\mathrm{d}t+\Sigma(X_t)\,\mathrm{d}W_t,\qquad \Sigma(x)\Sigma(x)^\top=a_0+\sum_{i=1}^n x_i\,a_i ,
$$

such that $a(x)=a_0+\sum_i x_ia_i$ is positive semidefinite for every $x\in\mathcal{D}$, together with the short rate

$$
r_t=c+d^\top X_t .
$$

**Conventions.** Positive semidefiniteness of $a(x)$ on $\mathcal{D}$ and the existence of a $\mathcal{D}$-valued solution are the admissibility requirements; they force, for instance, $a_i=0$ for the Gaussian coordinates $i>m$. With $r=X$, drift $\kappa(\theta-X)$ and $\sigma,\kappa>0$, the case $n=1$, $m=0$, $a(x)=\sigma^2$ is the Vasicek model, and the case $n=m=1$, $a(x)=\sigma^2x$ with $\theta>0$ is the Cox-Ingersoll-Ross model.

## Depends on

None.

## Proof depends on

None.

## Sources

- One-factor Gaussian instance: [O. Vasicek, An equilibrium characterization of the term structure, Journal of Financial Economics 5 (1977), 177-188](https://doi.org/10.1016/0304-405x(77)90016-2).
- One-factor square-root instance: [J. C. Cox, J. E. Ingersoll Jr. and S. A. Ross, A theory of the term structure of interest rates, Econometrica 53 (1985), 385-407](https://doi.org/10.2307/1911242).
