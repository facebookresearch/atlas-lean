# Regularization and singular support of oscillatory integrals

Let $\varphi$ be a phase function on $U \times (\mathbb{R}^N \setminus \{0\})$ and fix $m \in \mathbb{R}$, $0 < \rho \le 1$, and $0 \le \delta < 1$. Then the oscillatory integral $a \mapsto I_\varphi(a)$ is well-defined, independent of the cutoff $\chi$, continuous from $S^m_{\rho,\delta}(U \times \mathbb{R}^N)$ to $\mathcal{D}'(U)$, and smooth away from the critical projection of $\varphi$.

Specifically, define the fiber-critical set $C_\varphi$ and its base projection $S_\varphi \subseteq U$ by

$$
C_\varphi = \{(x, \theta) \in U \times (\mathbb{R}^N \setminus \{0\}) : \nabla_\theta \varphi(x, \theta) = 0\},
$$

$$
S_\varphi = \{x \in U : \exists \theta \in \mathbb{R}^N \setminus \{0\},\ (x, \theta) \in C_\varphi\}.
$$

1. **Existence and order.** For every $a \in S^m_{\rho,\delta}(U \times \mathbb{R}^N)$ and $u \in C_c^\infty(U)$, the regularized limit defining $\langle I_\varphi(a), u \rangle$ exists, is independent of the choice of $\chi \in \mathcal{S}(\mathbb{R}^N)$ with $\chi(0) = 1$, and defines a distribution $I_\varphi(a) \in \mathcal{D}'(U)$ of order at most $k$ for any integer $k \ge 0$ satisfying $m - k \min(\rho, 1 - \delta) < -N$.

2. **Continuity.** The map $a \mapsto I_\varphi(a)$ is continuous from $S^m_{\rho,\delta}(U \times \mathbb{R}^N)$ (with its Fréchet topology) into $\mathcal{D}'(U)$, and agrees with the Lebesgue integral $\int_{\mathbb{R}^N} e^{i\varphi(x,\theta)} a(x,\theta)\,d\theta$ whenever $m < -N$.

3. **Singular support bound.** The singular support of $I_\varphi(a)$ satisfies

    $$
    \operatorname{sing\,supp}(I_\varphi(a)) \subseteq S_\varphi.
    $$

## Depends on

- [Phase functions and oscillatory integrals](phase-function-and-oscillatory-integral.md)
- [Singular support of a distribution](../wavefront-sets/singular-support-of-a-distribution.md)

## Proof depends on

- [Phase functions and oscillatory integrals](phase-function-and-oscillatory-integral.md)
- [Singular support of a distribution](../wavefront-sets/singular-support-of-a-distribution.md)
- [Non-stationary phase estimate](non-stationary-phase-estimate.md)
- [Smooth partitions of unity subordinate to a finite open cover](../test-function-partition-of-unity.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, Theorem 7.8.2 and Section 7.8, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).
- Alain Grigis and Johannes Sjöstrand, *Microlocal Analysis for Differential Operators: An Introduction*, LMS Lecture Note Series 196, Cambridge University Press, 1994, Chapter 1, [DOI: 10.1017/cbo9780511721441](https://doi.org/10.1017/cbo9780511721441).
