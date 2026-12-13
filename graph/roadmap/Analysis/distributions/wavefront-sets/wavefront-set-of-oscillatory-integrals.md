# Wavefront set of an oscillatory integral

Let $\varphi$ be a real phase function on $U \times (\mathbb{R}^N \setminus \{0\})$ ($U \subseteq \mathbb{R}^n$ open, $n, N \ge 1$) and let $a \in S^m_{\rho,\delta}(U \times \mathbb{R}^N)$ with $0 < \rho \le 1$ and $0 \le \delta < 1$. Then the wavefront set of the oscillatory integral $I_\varphi(a)$ lies in the image of the fiber-critical set under $\nabla_x \varphi$.

Recall the fiber-critical set

$$
C_\varphi = \{(x, \theta) \in U \times (\mathbb{R}^N \setminus \{0\}) : \nabla_\theta \varphi(x, \theta) = 0\}.
$$

Since $\varphi$ is a phase function, $\nabla_x \varphi(x, \theta) \neq 0$ whenever $(x, \theta) \in C_\varphi$.

**Theorem.** The wavefront set of $I_\varphi(a) \in \mathcal{D}'(U)$ satisfies

$$
\mathrm{WF}(I_\varphi(a)) \subseteq \{(x, \nabla_x \varphi(x, \theta)) \in U \times (\mathbb{R}^n \setminus \{0\}) : (x, \theta) \in C_\varphi\}.
$$

Moreover, if $\Gamma \subseteq U \times (\mathbb{R}^N \setminus \{0\})$ is a closed conic subset containing the conic support of $a$, then $C_\varphi$ may be intersected with $\Gamma$ on the right-hand side.

## Depends on

- [Hörmander's wavefront set](hormander-wavefront-set.md)
- [Phase functions and oscillatory integrals](../oscillatory-integrals-and-kernels/phase-function-and-oscillatory-integral.md)

## Proof depends on

- [Hörmander's wavefront set](hormander-wavefront-set.md)
- [Phase functions and oscillatory integrals](../oscillatory-integrals-and-kernels/phase-function-and-oscillatory-integral.md)
- [Regularization and singular support of oscillatory integrals](../oscillatory-integrals-and-kernels/oscillatory-integral-regularization-and-sing-supp.md)
- [Non-stationary phase estimate](../oscillatory-integrals-and-kernels/non-stationary-phase-estimate.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, Theorem 8.1.9, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).
