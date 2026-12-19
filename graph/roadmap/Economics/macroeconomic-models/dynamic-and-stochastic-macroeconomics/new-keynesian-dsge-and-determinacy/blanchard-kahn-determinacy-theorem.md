# Blanchard–Kahn determinacy theorem

For a nonsingular linear rational expectations system with no unit-circle eigenvalues and nonsingular unstable-jump coupling block $C_{22}$, a unique non-explosive solution exists for every initial state when the number of unstable eigenvalues equals the number of non-predetermined variables.

Let $(A, B, n_1, n_2)$ be a [linear rational expectations system](linear-rational-expectations-system.md) such that $A$ is nonsingular and has no eigenvalues on the unit circle $|\lambda| = 1$. Let $J = C A C^{-1} = \operatorname{diag}(J_1, J_2)$ be its Jordan normal form, where every eigenvalue of $J_1 \in \mathbb{C}^{(n - m) \times (n - m)}$ satisfies $|\lambda| < 1$ and every eigenvalue of $J_2 \in \mathbb{C}^{m \times m}$ satisfies $|\lambda| > 1$. Partition $C$ conformably with $(n_1, n_2)$ columns and $(n - m, m)$ rows into blocks $C_{11}, C_{12}, C_{21}, C_{22}$, and let $\tilde{B} = C B$ have corresponding row blocks $\tilde{B}_1 \in \mathbb{C}^{(n-m) \times k}$ and $\tilde{B}_2 \in \mathbb{C}^{m \times k}$.

**Theorem (Blanchard–Kahn 1980, Proposition 1).**

1. **Determinacy ($m = n_2$):** If $m = n_2$ and the square block $C_{22} \in \mathbb{C}^{n_2 \times n_2}$ is invertible, then for every initial predetermined state $X_0$, there exists a unique non-explosive solution, with forward-looking jump coordinates

    $$
    P_t = -C_{22}^{-1} C_{21} X_t - C_{22}^{-1} \sum_{j=0}^{\infty} J_2^{-(j+1)} \tilde{B}_2 \mathbb{E}_t[z_{t+j}].
    $$

2. **Indeterminacy ($m < n_2$):** If $m < n_2$ and $C_{22}$ has full row rank $m$, then there exists an infinity of non-explosive solutions.
3. **No bounded solution ($m > n_2$):** If $m > n_2$, then for generic initial states $X_0$ and shock processes, no non-explosive solution exists.

**Proof sketch.** Transforming variables by $C$ decouples the stable block $J_1$ from the unstable block $J_2$. Because every eigenvalue of $J_2^{-1}$ has modulus strictly less than $1$ and $\mathbb{E}_t[\|z_{t+j}\|]$ is uniformly bounded, iterating the unstable block forward and imposing the non-explosiveness bound uniquely pins down $m$ linear combinations of $(X_t, P_t)$ as convergent discounted sums of expected future shocks. Comparing these $m$ stability restrictions against the $n_2$ free initial coordinates of $P_0$ yields the trichotomy.

## Depends on

- [Linear rational expectations difference system](linear-rational-expectations-system.md)

## Proof depends on

- [Linear rational expectations difference system](linear-rational-expectations-system.md)
- [Exponential stability of linear difference equations](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/stability-of-linear-systems/asymptotic-stability-linear-difference-equations.md)

## Sources

- Olivier Jean Blanchard and Charles M. Kahn, "The Solution of Linear Difference Models under Rational Expectations", *Econometrica* 48(5):1305–1311, 1980, [doi:10.2307/1912186](https://doi.org/10.2307/1912186), Proposition 1 (pp. 1307–1309).
