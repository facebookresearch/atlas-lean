# Bakushinskii's veto theorem

For an ill-posed linear operator equation with non-closed range, no noise-free (heuristic) parameter choice rule depending only on the noisy data $y^\delta$ can produce a convergent regularization method.

**Theorem (Bakushinskii, 1984).** Let $T : H_1 \to H_2$ be a bounded linear operator between Hilbert spaces over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. Suppose $(R_\alpha)_{\alpha \in (0, \alpha_0)}$ is a family of maps $R_\alpha : H_2 \to H_1$ and $\alpha : H_2 \to (0, \alpha_0)$ is a noise-free parameter choice rule (independent of $\delta$) such that for every $y \in \mathcal{D}(T^\dagger)$,

$$
\lim_{\delta \to 0^+} \sup \bigl\{ \|R_{\alpha(y^\delta)} y^\delta - T^\dagger y\| : y^\delta \in H_2,\ \|y^\delta - y\| \le \delta \bigr\} = 0.
$$

Then $T^\dagger$ is continuous on $\mathcal{D}(T^\dagger)$, and hence $\operatorname{range}(T)$ is closed in $H_2$. Equivalently, if $\operatorname{range}(T)$ is not closed, no heuristic parameter choice rule yields a convergent regularization method on $\mathcal{D}(T^\dagger)$.

**Proof.** Fix any $y \in \mathcal{D}(T^\dagger)$. Taking $y^\delta = y$, which satisfies $\|y^\delta - y\| = 0 \le \delta$ for every $\delta > 0$, the convergence hypothesis yields $\|R_{\alpha(y)} y - T^\dagger y\| \to 0$ as $\delta \to 0^+$, hence $R_{\alpha(y)} y = T^\dagger y$ for every $y \in \mathcal{D}(T^\dagger)$. Now let $(y_n)$ be any sequence in $\mathcal{D}(T^\dagger)$ converging to $y \in \mathcal{D}(T^\dagger)$, and set $\delta_n := \|y_n - y\| + 1/n \to 0^+$. Then $\|y_n - y\| \le \delta_n$, so

$$
\|T^\dagger y_n - T^\dagger y\| = \|R_{\alpha(y_n)} y_n - T^\dagger y\| \le \sup_{\|z - y\| \le \delta_n} \|R_{\alpha(z)} z - T^\dagger y\| \to 0.
$$

Therefore $T^\dagger$ is continuous on $\mathcal{D}(T^\dagger)$, which implies that $\operatorname{range}(T)$ is closed.

## Depends on

- [Linear regularization method and parameter choice rule](linear-regularization-method.md)
- [Boundedness of the Moore–Penrose inverse is equivalent to closed range](moore-penrose-bounded-iff-closed-range.md)

## Proof depends on

- [Linear regularization method and parameter choice rule](linear-regularization-method.md)
- [Boundedness of the Moore–Penrose inverse is equivalent to closed range](moore-penrose-bounded-iff-closed-range.md)

## Sources

- A. B. Bakushinskii, [*Remarks on choosing a regularization parameter using the quasi-optimality and ratio criterion*](https://doi.org/10.1016/0041-5553(84)90253-2), USSR Comput. Math. Math. Phys. 24(4) (1984), 181–182.
- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Section 3.1, Theorem 3.3 (pp. 59–60).
