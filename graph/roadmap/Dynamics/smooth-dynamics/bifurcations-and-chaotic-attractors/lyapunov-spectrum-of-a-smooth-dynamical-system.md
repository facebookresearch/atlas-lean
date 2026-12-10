# Lyapunov spectrum of a smooth dynamical system

Let $f : M \to M$ be a $C^1$ diffeomorphism of a compact $d$-dimensional Riemannian manifold $M$ ($d \ge 1$) preserving a Borel probability measure $\mu$. By the Oseledets multiplicative ergodic theorem applied to $D_x f^n$, the exponential growth rates of nonzero tangent vectors form a decreasing tuple $\lambda_1(x) \ge \cdots \ge \lambda_d(x)$ for $\mu$-a.e. $x$, the **Lyapunov spectrum**.

## Definition

Since $M$ is compact and $f$ is a $C^1$ diffeomorphism, both $\log^+ \|D_x f\|$ and $\log^+ \|(D_x f)^{-1}\|$ are bounded and hence $\mu$-integrable. By Oseledets's theorem, on a full-$\mu$-measure $f$-invariant Borel set $\Omega \subseteq M$, every $x \in \Omega$ admits a $Df$-invariant measurable splitting

$$
T_x M = E_1(x) \oplus E_2(x) \oplus \cdots \oplus E_{s(x)}(x)
$$

and distinct finite real numbers $\chi_1(x) > \chi_2(x) > \cdots > \chi_{s(x)}(x)$ with multiplicities $m_i(x) = \dim E_i(x) \ge 1$ ($\sum_{i=1}^{s(x)} m_i(x) = d$) such that for every nonzero $v \in E_i(x)$,

$$
\lim_{n \to \pm\infty} \frac{1}{n} \log \|D_x f^n(v)\| = \chi_i(x).
$$

The **Lyapunov spectrum** at $x \in \Omega$ is the $d$-tuple $\lambda_1(x) \ge \lambda_2(x) \ge \cdots \ge \lambda_d(x)$ obtained by listing each $\chi_i(x)$ with multiplicity $m_i(x)$ in nonincreasing order. Equivalently, in terms of the singular values $\sigma_1 \ge \cdots \ge \sigma_d > 0$ of $D_x f^n$,

$$
\lambda_k(x) = \lim_{n \to \infty} \frac{1}{n} \log \sigma_k(D_x f^n) \qquad (1 \le k \le d).
$$

When $\mu$ is ergodic, the tuple $(\lambda_1, \dots, \lambda_d)$ is constant $\mu$-almost everywhere, and $\sum_{k=1}^d \lambda_k = \int_M \log |\det D_x f|\, d\mu(x)$ gives the asymptotic volume contraction rate.

## Depends on

- [Which vectors grow at which rates?](../../ergodic-theory/measured-matrix-cocycles/lyapunov-flags.md)

## Proof depends on

None.

## Sources

- V. I. Oseledets, "A multiplicative ergodic theorem. Lyapunov characteristic numbers for dynamical systems", *Trudy Moskov. Mat. Obshch.* 19 (1968), 179–210; English translation in *Transactions of the Moscow Mathematical Society* 19 (1968), 197–231.
- L. Barreira and Ya. Pesin, [*Nonuniform Hyperbolicity: Dynamics of Systems with Nonzero Lyapunov Exponents*](https://doi.org/10.1017/CBO9781107326026), Cambridge University Press, 2007, Chapter 3, Theorem 3.4.3.
