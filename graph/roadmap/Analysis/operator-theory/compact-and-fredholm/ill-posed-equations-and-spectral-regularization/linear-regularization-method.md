# Linear regularization method and parameter choice rule

A regularization method for $T x = y$ replaces the possibly unbounded Moore–Penrose inverse $T^\dagger$ by a family of continuous operators $(R_\alpha)_{\alpha > 0}$ paired with a parameter choice rule $\alpha(\delta, y^\delta)$ that recovers $T^\dagger y$ as the noise level $\delta \to 0^+$.

Let $T : H_1 \to H_2$ be a bounded linear operator between Hilbert spaces over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, and let $\alpha_0 \in (0, \infty]$. A **regularization operator family** is a collection $(R_\alpha)_{\alpha \in (0, \alpha_0)}$ of continuous (not necessarily linear) maps $R_\alpha : H_2 \to H_1$ (a **linear regularization family** when every $R_\alpha$ is a bounded linear operator). Paired with a **parameter choice rule** $\alpha : (0, \infty) \times H_2 \to (0, \alpha_0)$, the pair $(R_\alpha, \alpha)$ is a **convergent regularization method** for $T^\dagger$ if for every $y \in \mathcal{D}(T^\dagger)$ there exists $\delta_0 > 0$ such that $\alpha(\delta, y^\delta)$ is well-defined whenever $\|y^\delta - y\| \le \delta \le \delta_0$, and

$$
\lim_{\delta \to 0^+} \sup \bigl\{ \|R_{\alpha(\delta, y^\delta)} y^\delta - T^\dagger y\| : y^\delta \in H_2,\ \|y^\delta - y\| \le \delta \bigr\} = 0,
$$

together with $\lim_{\delta \to 0^+} \sup_{\|y^\delta - y\| \le \delta} \alpha(\delta, y^\delta) = 0$.

A parameter choice rule is called **a priori** if $\alpha = \alpha(\delta)$ depends only on $\delta$, **a posteriori** if $\alpha = \alpha(\delta, y^\delta)$ depends on both $\delta$ and $y^\delta$, and **heuristic** (or **noise-free**) if $\alpha = \alpha(y^\delta)$ is independent of $\delta$.

## Depends on

- [Moore–Penrose generalized inverse of a bounded linear operator](moore-penrose-generalized-inverse.md)

## Proof depends on

None.

## Sources

- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Section 3.1, Definitions 3.1 and 3.2 (pp. 57–59).
- A. Kirsch, [*An Introduction to the Mathematical Theory of Inverse Problems*](https://doi.org/10.1007/978-3-030-63343-1), 3rd ed., Springer, 2021: Section 2.1, Definition 2.2.
