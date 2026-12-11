# Pieri's formula

Let $1 \le k \le n$ and let $\sigma_\lambda \in H^{2|\lambda|}(\mathrm{Gr}(n, k); \mathbb{Z})$ be the [Schubert classes](schubert-basis-theorem.md) of the Grassmannian of $k$-dimensional subspaces of $\mathbb{C}^n$, indexed by the partitions $\lambda$ with at most $k$ parts, all of size at most $n - k$. For $0 \le r \le n - k$ write $\sigma_r$ for the class of the partition $(r, 0, \dots, 0)$; it is the class of the variety of subspaces $V$ that have a nonzero intersection with a fixed subspace of dimension $n - k + 1 - r$.

**Theorem.** For every such $\lambda$ and $r$,

$$\sigma_r \cdot \sigma_\lambda = \sum_{\nu} \sigma_\nu,$$

where the sum is over the partitions $\nu$ with at most $k$ parts, all of size at most $n - k$, such that $|\nu| = |\lambda| + r$ and

$$\nu_1 \ge \lambda_1 \ge \nu_2 \ge \lambda_2 \ge \dots \ge \nu_k \ge \lambda_k .$$

The condition says that the Young diagram of $\nu$ is obtained from that of $\lambda$ by adding $r$ boxes, no two of them in the same column: $\nu / \lambda$ is a horizontal strip of size $r$.

In terms of intersections: let $|\lambda| + |\mu| = k(n - k) - r$ and let $F_\bullet$, $E_\bullet$, $H_\bullet$ be three complete flags in general position. Then $\Omega_\lambda(F_\bullet) \cap \Omega_\mu(E_\bullet) \cap \Omega_{(r)}(H_\bullet)$ is a single point if $\mu^c / \lambda$ is a horizontal strip, where $\mu^c = (n - k - \mu_k, \dots, n - k - \mu_1)$ is the complement of $\mu$ in the rectangle, and it is empty otherwise.

The classes $\sigma_1, \dots, \sigma_{n-k}$ generate the ring $H^*(\mathrm{Gr}(n, k); \mathbb{Z})$, so the formula determines all products of Schubert classes.

## Depends on

- [Basis theorem for Schubert classes](schubert-basis-theorem.md)

## Expansion

This page is still to be broken down. A good expansion states the formula after the pages on Schubert varieties and their classes exist, with a definition page for horizontal strips, and has a separate statement page for the fact that the special classes $\sigma_r$ generate the cohomology ring.

## Sources

- M. Gillespie, *Variations on a theme of Schubert calculus*, in *Recent Trends in Algebraic Combinatorics*, Association for Women in Mathematics Series 16, Springer, 2019, pp. 115–158: Definition 4.5 (complementary partitions), Definition 4.16 (horizontal strips), the formula for $\sigma_{(r)} \cdot \sigma_\lambda$ before Theorem 4.21, Theorem 4.21 (Pieri rule, in terms of intersections) and the remark after it on generators (numbering read in arXiv:1804.08164v3).
- W. Fulton, *Young Tableaux*, London Mathematical Society Student Texts 35, Cambridge University Press, 1997; Gillespie refers to it for the full proof.
