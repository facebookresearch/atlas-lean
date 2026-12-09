# Euler-Maruyama scheme for the OU process

The Euler-Maruyama scheme replaces the scalar Ornstein-Uhlenbeck SDE $dX_t = -\theta(X_t-\mu)\,dt+\sigma\,dB_t$ with a recursion on the grid $t_k = kh$, where $\theta>0$, $h>0$, and $\mu,\sigma,x_0\in\mathbb R$. On a measurable probability space $(\Omega,P)$, given independent innovations $\varepsilon_k\sim N(0,\sigma^2h)$ for every $k\in\mathbb N$, the scheme is a sequence $X:\mathbb N\to\Omega\to\mathbb R$ defined by $X_0(\omega)=x_0$ and $X_{k+1}(\omega)=X_k(\omega)-\theta(X_k(\omega)-\mu)h+\varepsilon_k(\omega)$ for every index and path. Each step applies the drift once and adds one Gaussian increment of variance $\sigma^2 h$. The result is a Gaussian AR(1) chain around $\mu$ with coefficient $1 - \theta h$.

## Setting

Fix parameters $\theta > 0$ (mean-reversion rate), $\mu \in \mathbb{R}$ (long-run mean), $\sigma > 0$ (noise intensity) and a deterministic initial value $y \in \mathbb{R}$. The scalar OU SDE driven by a standard Brownian motion $(W_t)_{t \ge 0}$ is

$$
dX_t = -\theta (X_t - \mu)\, dt + \sigma\, dW_t, \qquad X_0 = y,
$$

whose centred process $X-\mu$ obeys the equation in [Ornstein–Uhlenbeck process from a deterministic start](../../ornstein-uhlenbeck-process/ornstein-uhlenbeck-process-from-a-deterministic-start.md).

Fix a step size $h > 0$ and the grid $t_k = kh$ for $k \in \{0, 1, 2, \dots\}$. On a finite horizon $T > 0$, take $h = T/N$ for an integer $N \ge 1$ and compute grid values up to $k=N$.

## Definition

Let $(Z_k)_{k \ge 0}$ be i.i.d. standard normal random variables, independent of the deterministic start $y$. The **Euler-Maruyama chain with step $h$** for the OU SDE is the sequence $(Y_k)_{k \ge 0}$ defined by $Y_0 = y$ and

$$
Y_{k+1} = Y_k - \theta (Y_k - \mu)\, h + \sigma \sqrt{h}\, Z_k, \qquad k \ge 0.
$$

$Y_k$ is the approximation of $X_{t_k}$.

**Coupled (strong) convention.** When the chain is built on the same probability space as $X$, set

$$
Z_k = \frac{W_{(k+1)h} - W_{kh}}{\sqrt{h}},
$$

which is well defined because $h > 0$. By independent stationary Brownian increments, these $Z_k$ are i.i.d. $N(0,1)$. The recursion then reads $Y_{k+1} = Y_k - \theta (Y_k - \mu) h + \sigma (W_{(k+1)h} - W_{kh})$. This coupling is the one used to compare $Y_k$ with $X_{t_k}$ pathwise.

**Uncoupled (weak) convention.** When only the laws of the $Y_k$ matter, any i.i.d. $N(0,1)$ sequence may be used. Both conventions define the same joint law of $(Y_0, Y_1, \dots)$.

## Equivalent AR(1) form

Write $a = 1 - \theta h$ and $D_k = Y_k - \mu$. The recursion is equivalent to

$$
D_{k+1} = a\, D_k + \sigma \sqrt{h}\, Z_k, \qquad D_0 = y - \mu,
$$

so $(Y_k)$ is a Gaussian AR(1) chain around $\mu$ with coefficient $a = 1 - \theta h$ and innovation variance $\sigma^2 h$. For a horizon $T=Nh$, make $N$ updates, using increments indexed $0\le k<N$. The resulting grid values are indexed $0\le k\le N$.

## Remarks

- The chain is a time-homogeneous Markov chain on $\mathbb{R}$ with Gaussian transition kernel $N\big(\mu + a(x - \mu), \sigma^2 h\big)$ from state $x$.
- The [finite-step moments](euler-ou-transient-mean-and-variance.md) compare this recursion to the continuous process.

## Expansion

Statement prerequisites:

- [Ornstein–Uhlenbeck process from a deterministic start](../../ornstein-uhlenbeck-process/ornstein-uhlenbeck-process-from-a-deterministic-start.md)

## Sources

- D. J. Higham, [“An Algorithmic Introduction to Numerical Simulation of Stochastic Differential Equations”](https://doi.org/10.1137/S0036144500378302), *SIAM Review* 43 (2001), §4, equation (4.3). Take the linear drift and constant noise coefficient of the scalar Ornstein–Uhlenbeck equation.
