# Euler-Maruyama scheme for the OU process

The Euler-Maruyama scheme replaces the scalar Ornstein-Uhlenbeck SDE with a recursion on the grid $t_k = kh$. Each step applies the drift once and adds one Gaussian increment of variance $\sigma^2 h$. The result is a Gaussian AR(1) chain with coefficient $1 - \theta h$.

## Setting

Fix parameters $\theta > 0$ (mean-reversion rate), $\mu \in \mathbb{R}$ (long-run mean), $\sigma > 0$ (noise intensity) and a deterministic initial value $y \in \mathbb{R}$. The scalar OU SDE driven by a standard Brownian motion $(W_t)_{t \ge 0}$ is

$$
dX_t = -\theta (X_t - \mu)\, dt + \sigma\, dW_t, \qquad X_0 = y,
$$

whose centred process $X-\mu$ obeys the equation in [Ornstein–Uhlenbeck process from a deterministic start](../../ornstein-uhlenbeck-process/ornstein-uhlenbeck-process-from-a-deterministic-start.md).

Fix a step size $h > 0$ and the grid $t_k = kh$ for $k \in \{0, 1, 2, \dots\}$. On a finite horizon $T > 0$, take $h = T/N$ for an integer $N \ge 1$ and restrict $k$ to $\{0, 1, \dots, N\}$.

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

so $(Y_k)$ is a Gaussian AR(1) chain around $\mu$ with coefficient $a = 1 - \theta h$ and innovation variance $\sigma^2 h$. Unrolling the recursion gives, for every $k \ge 1$,

$$
Y_k = \mu + a^k (y - \mu) + \sigma \sqrt{h} \sum_{j=0}^{k-1} a^{\,k-1-j} Z_j .
$$

The unrolled sum is a finite linear combination of independent Gaussians, so each $Y_k$ is Gaussian. In particular $\mathbb{E}[Y_k] = \mu + (1 - \theta h)^k (y - \mu)$. The sign and size of $a$ depend on $h$: $a \in (0,1)$ for $0 < \theta h < 1$, $a = 0$ at $\theta h = 1$, $a \in (-1, 0)$ for $1 < \theta h < 2$, $a = -1$ at $\theta h = 2$, and $|a| > 1$ for $\theta h > 2$. No step-size restriction is part of the definition.

## Remarks

- The chain is a time-homogeneous Markov chain on $\mathbb{R}$ with Gaussian transition kernel $N\big(\mu + a(x - \mu), \sigma^2 h\big)$ from state $x$.
- The exact OU transition over one step has coefficient $e^{-\theta h}$ and variance $\sigma^2 (1 - e^{-2\theta h})/(2\theta)$. The scheme replaces these with $1 - \theta h$ and $\sigma^2 h$, which agree to first order in $h$. This page only defines the scheme and does not quantify the discrepancy.

## Depends on

- [Ornstein–Uhlenbeck process from a deterministic start](../../ornstein-uhlenbeck-process/ornstein-uhlenbeck-process-from-a-deterministic-start.md)

## Proof depends on

None.

## Sources

- D. J. Higham, [An Algorithmic Introduction to Numerical Simulation of Stochastic Differential Equations](https://doi.org/10.1137/S0036144500378302), *SIAM Review* 43 (2001), section 4 (Euler–Maruyama).
