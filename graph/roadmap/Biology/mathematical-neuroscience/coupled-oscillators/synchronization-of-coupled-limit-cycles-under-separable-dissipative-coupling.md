# Synchronization of coupled limit cycles under separable dissipative coupling

**Local dynamics.** Let $n \ge 2$, let $f : \mathbb R^n \to \mathbb R^n$ be of class $C^2$, and let $u$ be a solution of $\dot x = f(x)$ defined for all $t \in \mathbb R$ that satisfies $u(t+1)=u(t)$ and $f(u(t)) \ne 0$ for every $t$. The period need not be minimal. Let $O(t) = (v(t), z_1(t), \dots, z_{n-1}(t))$ be a $C^1$, $1$-periodic family of $n \times n$ matrices whose columns are orthonormal for every $t$, with first column $v(t)=f(u(t))/\|f(u(t))\|_2$, and write $Z = (z_1, \dots, z_{n-1})$. With the [Jacobian](orbit-jacobian.md) $Df(u(t))$ along the orbit, let

$$A(t) = Z^{T} Df(u)\, Z - Z^{T} Z'$$

be the [transverse linearization](transverse-linearization.md), and $\mu_1(t)$ the [largest eigenvalue](largest-symmetric-eigenvalue.md) of its [symmetric part](symmetric-part.md) $A^s = \frac12 (A + A^{T})$. Assume that $\mu_1$ is integrable on $[0, 1]$ and that $\int_0^1 \mu_1(t)\, dt = -\mu$ for some $\mu > 0$.

**Network.** Let $N \ge 2$, let $\mathbf D$ be a real $N \times N$ matrix whose kernel is spanned by $\mathbf 1_N = (1, \dots, 1)$, let $\mathbf S$ be the $(N-1) \times N$ [first-difference matrix](first-difference.md), $(\mathbf S x)_i = x_{i+1} - x_i$, and let $\hat{\mathbf D}$ be an $(N-1) \times (N-1)$ matrix with $\mathbf S \mathbf D = \hat{\mathbf D} \mathbf S$ and $y^{T} \hat{\mathbf D} y < 0$ for every $y \ne 0$. Let $L$ be a real symmetric positive semidefinite $n \times n$ matrix. The [coupled field](coupled-field.md) with strength $g$ gives oscillator $i$ the velocity

$$\dot x_i = f(x_i) + g \sum_{j=1}^{N} \mathbf D_{ij}\, L\, x_j, \qquad x = (x_1, \dots, x_N) \in \mathbb R^{Nn},$$

that is, $\dot x = f(x) + g\,(\mathbf D \otimes L)\, x$, where $f$ in the vector formula acts separately on each oscillator. Use the Euclidean norm on all network coordinates.

**Partial-coupling condition.** With $c = v^{T} Df(u)\, v$ and $(Df)^s$ the symmetric part of $Df(u(t))$, let

$$L_1^s = \begin{pmatrix} \tfrac12 c & v^{T} (Df)^s Z \\ Z^{T} (Df)^s v & A^s - \tfrac12 c\, I_{n-1} \end{pmatrix}$$

be the [partial stability matrix](partial-stability-matrix.md). For an orthonormal family $p_1, \dots, p_l$ ($l \ge 1$) spanning $\ker L$, let $G(t)$ be the [$l \times l$ matrix](kernel-stability-matrix.md) $G_{ij}(t)=\langle L_1^s(t)\,O(t)^Tp_i,\ O(t)^Tp_j\rangle$ using the Euclidean inner product, and $\lambda_1(t)$ the largest eigenvalue of its symmetric part. Assume that either $L$ is positive definite (full coupling), or there is such a family $p_1, \dots, p_l$ for which $\lambda_1$ is integrable on $[0, 1]$ and $\int_0^1 \lambda_1(t)\, dt < 0$ (partial coupling).

**Theorem (synchronization).** There is $g_0 > 0$ such that for every $g > g_0$ the [synchronous orbit](synchronous-orbit.md) $\mathbf 1_N \otimes u(t) = (u(t), \dots, u(t))$ is an [exponentially stable cycle](exponentially-stable-cycle.md) of the coupled field: it is a $1$-periodic solution with nonvanishing velocity, and there are $\delta > 0$, $C > 0$ and $r > 0$ such that every [state](state.md) $x_0$ at distance less than $\delta$ from the orbit is the initial state of a solution defined for all $t \ge 0$, and for every $T\ge 0$, every solution $x$ with $x(0)=x_0$ on the closed interval $[0,T]$ satisfies

$$\operatorname{dist}\big(x(t), \text{orbit}\big) \le C\, e^{-r t} \operatorname{dist}\big(x_0, \text{orbit}\big) \qquad (0 \le t \le T),$$

where distance is the infimum of Euclidean distances to the points $\mathbf 1_N \otimes u(s)$ for $s\in\mathbb R$, so that the common phase of the cycle stays free.

## Sources

- Georgi S. Medvedev, "Synchronization of Coupled Limit Cycles", Journal of Nonlinear Science 21 (2011), 441–464, <https://doi.org/10.1007/s00332-010-9088-4>; numbering as in arXiv:1005.4074: Lemma 2.1, Assumption 2.2, Lemma 2.3, Definitions 2.4, 2.5 and 2.7, Assumption 2.9 and Theorem 2.10.
