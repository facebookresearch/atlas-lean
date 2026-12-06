# Joseph-form covariance update and positive-semidefinite preservation

For any linear measurement gain matrix $K \in \mathbb{R}^{n \times p}$ (optimal or not), the updated state error covariance equals the symmetric Joseph form $P^+(K) = (I_n - K H) P^- (I_n - K H)^\top + K R K^\top$, which preserves symmetry and positive semidefiniteness for every $K$ and simplifies to $(I_n - K^\star H) P^-$ at the optimal Kalman gain $K^\star$.

Let $x - \hat x^-$ be a zero-mean prior state error with covariance $P^- \in \mathbb{R}^{n \times n}$ ($P^- \succeq 0$), let $z = H x + v$ with $H \in \mathbb{R}^{p \times n}$ and uncorrelated zero-mean measurement noise $v$ having covariance $R \in \mathbb{R}^{p \times p}$ ($R \succeq 0$), and form the linear update $\hat x^+ = \hat x^- + K(z - H\hat x^-)$ using an arbitrary gain $K \in \mathbb{R}^{n \times p}$. Then:

1. **Exact Joseph-form covariance.** The posterior error $e^+ = x - \hat x^+ = (I_n - K H) e^- - K v$ has exact covariance

    $$
    P^+(K) = (I_n - K H) P^- (I_n - K H)^\top + K R K^\top.
    $$

2. **Unconditional PSD preservation and the optimal gain.** For every $K \in \mathbb{R}^{n \times p}$, $P^+(K)$ is symmetric positive semidefinite. When $S = H P^- H^\top + R$ is invertible, the first variation of $P^+(K)$ vanishes at the gain $K^\star = P^- H^\top S^{-1}$, and $P^+(K^\star) = (I_n - K^\star H) P^-$.

**Proof.** Since $e^-$ and $v$ are uncorrelated, expanding $\mathbb{E}[((I_n - K H)e^- - K v)((I_n - K H)e^- - K v)^\top]$ directly gives part 1. For any $y \in \mathbb{R}^n$,

$$
y^\top P^+(K) y = y^\top (I_n - K H) P^- (I_n - K H)^\top y + y^\top K R K^\top y \ge 0,
$$

and if $P^-, R \succ 0$ then $y^\top P^+(K) y = 0$ forces $K^\top y = 0$ and $(I_n - K H)^\top y = y = 0$, proving $P^+(K) \succ 0$. Expanding $P^+(K) = P^- - K H P^- - P^- H^\top K^\top + K S K^\top$ and completing the square around $K^\star = P^- H^\top S^{-1}$ yields

$$
P^+(K) = \big(P^- - P^- H^\top S^{-1} H P^-\big) + (K - K^\star) S (K - K^\star)^\top,
$$

giving part 2.

## Depends on

- [Kalman gain](../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/gain.md)
- [Schur form of the updated covariance](../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/update-cov-eq.md)

## Proof depends on

- [Kalman gain](../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/gain.md)
- [Schur form of the updated covariance](../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/update-cov-eq.md)

## Expansion

Derived here, not stated in the cited sources: $P^+(K)$ is positive definite if $P^- \succ 0$ and $R \succ 0$; when $S$ is invertible, completing the square gives

$$
P^+(K) = P^+(K^\star) + (K - K^\star) S (K - K^\star)^\top,
$$

so $K^\star$ is the unique global minimizer of $P^+(K)$ in the Loewner order. The proof above shows both.

## Sources

- T. D. Barfoot, *State Estimation for Robotics*, Cambridge University Press, 2017, [doi:10.1017/9781316671528](https://doi.org/10.1017/9781316671528), Chapter 3, Section 3.3.4, Kalman filter via gain optimization (Joseph form), pp. 69–70.
