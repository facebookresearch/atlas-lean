# The bracket of a bounded continuous martingale

Let $M$ be a real continuous martingale with $M_0=0$ for a filtration satisfying the usual conditions. Suppose that $|M_t|\le K$ for all $t\ge 0$ almost surely, for a deterministic $K<\infty$. Let $Q^n_t$ be the sum of squared increments on the grid of mesh $2^{-n}$, with the last interval cut off at $t$. Its limit $A$ in $L^2(\Omega;C([0,T]))$ on every finite horizon $T$ has a continuous adapted version with nondecreasing paths and $A_0=0$. For this version, $M^2-A$ is a true martingale. We write $A=\langle M\rangle$.

## Proof

The uniform $L^2$ limits agree on overlapping time intervals. A subsequence converges uniformly almost surely on each bounded interval, so the limit has a continuous adapted version. Each $Q^n$ starts at zero and is nondecreasing **at grid points**, though not necessarily between them. For any two dyadic times the inequality therefore passes to the limit; continuity extends it to all pairs of times.

Write $u_j=j2^{-n}$. Telescoping squares gives

$$
M_t^2-Q^n_t=2\sum_{j:\,u_j<t} M_{u_j}\bigl(M_{u_{j+1}\wedge t}-M_{u_j}\bigr).
$$

On a fixed finite horizon this is a finite martingale transform with bounded, left-endpoint coefficients. At each time the left side converges in $L^1$ to $M_t^2-A_t$. Conditional expectation is continuous in $L^1$, so the martingale identities pass to the limit.

## Depends on

- [Uniform $L^2$ convergence of dyadic squared-increment sums](dyadic-quadratic-variation-of-bounded-continuous/uniform-l2-convergence-of-dyadic-squared-increment-sums.md)

## Proof depends on

- [Taking out a measurable factor in conditional expectation](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)

## Sources

- D. Chua, [*Stochastic Calculus and Applications*, §2.4, Quadratic variation](https://dec41.user.srcf.net/h/III_L/stochastic_calculus_and_applications/2_4), bounded-martingale step in the proof of the quadratic variation theorem (dyadic transform, monotonicity on the grid, and passage to the limit).
