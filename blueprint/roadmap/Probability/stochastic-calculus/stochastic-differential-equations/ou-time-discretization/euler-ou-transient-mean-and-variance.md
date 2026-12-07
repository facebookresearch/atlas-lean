# Finite-step Euler mean and variance for OU

From a deterministic start, the Euler-Maruyama scheme for the scalar Ornstein-Uhlenbeck equation has an exactly Gaussian law at every step $n\ge 0$. This page gives its mean and variance in closed form, including the boundary case $\theta h=2$, and compares them with the exact OU transient moments at the grid times $t_n=nh$.

## Setting

Fix real parameters $\theta>0$ and $\sigma>0$, a step size $h>0$, and a deterministic initial value $y\in\mathbb{R}$. Let $W$ be a standard Brownian motion. Define the increments $\Delta W_k=W_{(k+1)h}-W_{kh}$ for integers $k\ge 0$. These are independent with law $\mathcal{N}(0,h)$.

Use the centred case (long-run mean zero); for a nonzero long-run mean apply the calculation to deviations from it. The Euler-Maruyama scheme for $dX_t=-\theta X_t\,dt+\sigma\,dW_t$ is

$$
Y_0=y,\qquad Y_{k+1}=Y_k-\theta h\,Y_k+\sigma\,\Delta W_k=a\,Y_k+\sigma\,\Delta W_k,\qquad k\ge 0,
$$

where $a=1-\theta h$. Write $\mathcal{N}(m,0)$ for the Dirac mass at $m$.

## Theorem

For every integer $n\ge 0$, the random variable $Y_n$ has the Gaussian law $\mathcal{N}(m_n,v_n)$, where

$$
m_n=a^n y,\qquad v_n=\sigma^2 h\sum_{j=0}^{n-1}a^{2j}.
$$

The empty sum is $0$, so $m_0=y$, $v_0=0$, and $Y_0=y$ almost surely.

The variance has the following closed forms.

1. If $\theta h\ne 2$, then $a^2\neq 1$. Since $1-a^2=\theta h(2-\theta h)$ is nonzero, the geometric sum gives

$$
v_n=\sigma^2 h\,\frac{1-a^{2n}}{1-a^2}=\frac{\sigma^2\left(1-(1-\theta h)^{2n}\right)}{\theta(2-\theta h)}.
$$

2. If $\theta h=2$, then $a=-1$, $m_n=(-1)^n y$, and $v_n=n\sigma^2 h$. The quotient formula in case 1 does not apply because its denominator vanishes.

## Comparison with the exact OU transient law

By [Ornstein–Uhlenbeck process from a deterministic start](../../ornstein-uhlenbeck-process/ornstein-uhlenbeck-process-from-a-deterministic-start.md), the solution $X$ with $X_0=y$ satisfies $X_{t_n}\sim\mathcal{N}(\mu_n,s_n)$ at $t_n=nh$. Here $\mu_n=e^{-\theta nh}y$, with

$$
s_n=\frac{\sigma^2\left(1-e^{-2\theta nh}\right)}{2\theta}\quad(\theta>0).
$$

The scheme therefore replaces the one-step factor $e^{-\theta h}$ by its first-order truncation $a=1-\theta h$. The finite-step errors are exactly

$$
m_n-\mu_n=\left((1-\theta h)^n-e^{-\theta nh}\right)y,\qquad v_n-s_n=\sigma^2 h\sum_{j=0}^{n-1}(1-\theta h)^{2j}-s_n.
$$

Both errors vanish at $n=0$ for every $\theta$. This page makes no claim about convergence rates in $h$ for these differences.

## Proof

Unrolling the recursion by induction on $n$ gives

$$
Y_n=a^n y+\sigma\sum_{k=0}^{n-1}a^{\,n-1-k}\,\Delta W_k,\qquad n\ge 0.
$$

For $n=0$ this is the initial condition. For the inductive step, multiply the formula for $Y_n$ by $a$ and add $\sigma\,\Delta W_n$.

The sum is a finite linear combination of the independent centered Gaussians $\Delta W_0,\dots,\Delta W_{n-1}$, so $Y_n$ is Gaussian. When every coefficient is zero, $Y_n$ is degenerate at its mean. The mean is $a^n y$ because each $\Delta W_k$ has mean $0$.

By independence, the variance is $\sigma^2\sum_{k=0}^{n-1}a^{2(n-1-k)}h$. Reindexing with $j=n-1-k$ gives $v_n$.

For the closed forms, a finite geometric sum with ratio $r=a^2\neq 1$ equals $(1-r^n)/(1-r)$. Substituting $1-a^2=\theta h(2-\theta h)$ and cancelling $h>0$ gives case 1. When $a^2=1$, every term equals $1$, so the sum is $n$. Under $\theta>0$ and $h>0$, the only such case is $\theta h=2$. The comparison formulas follow by subtracting the cited exact moments. $\blacksquare$

## Depends on

- [Euler–Maruyama scheme for OU](euler-maruyama-scheme-for-ou.md)
- [Ornstein–Uhlenbeck process from a deterministic start](../../ornstein-uhlenbeck-process/ornstein-uhlenbeck-process-from-a-deterministic-start.md)

## Proof depends on

- [Euler–Maruyama scheme for OU](euler-maruyama-scheme-for-ou.md)
- [Ornstein–Uhlenbeck process from a deterministic start](../../ornstein-uhlenbeck-process/ornstein-uhlenbeck-process-from-a-deterministic-start.md)

## Sources

- T. J. Sargent and J. Stachurski, [“AR(1) Processes,” *A First Course in Quantitative Economics with Python*, §§39.2.1–39.2.2, equations (39.2)–(39.3)](https://intro.quantecon.org/ar1_processes.html#moving-average-representation). Their finite moving-average expansion, Gaussian law, and variance recursion specialize to $a=1-\theta h$, intercept zero, innovation standard deviation $c=\sigma\sqrt h$, and deterministic $X_0=y$. Summing the innovation variances gives $v_n$; at $a=-1$ the sum has $n$ equal terms, without division by zero.
- S. Särkkä and A. Solin, [*Applied Stochastic Differential Equations*, example 6.2, printed p. 81, equations (6.27)–(6.30)](https://users.aalto.fi/~asolin/sde-book/sde-book.pdf#page=89), Cambridge University Press, 2019. Their exact conditional law is Gaussian with mean $e^{-\lambda(t-s)}x(s)$ and variance $q(1-e^{-2\lambda(t-s)})/(2\lambda)$. Set $s=0$, $t=nh$, $\lambda=\theta$ and $q=\sigma^2$ for the continuous comparison; it is not the Euler law.
