# Certified robustness radius from local Lipschitz constants and class margins

If a classifier's score differences $f_a - f_j$ ($j \ne a$) have local $\ell_p$-Lipschitz constants $L_{a, j} > 0$ on a ball around $x$, then prediction $a$ is provably invariant throughout the open ball of radius $\min_{j \ne a} (f_a(x) - f_j(x)) / L_{a, j}$.

Let $d \ge 1$, let $Y$ be a finite label set with $|Y| \ge 2$, let $\|\cdot\|_p$ be an $\ell_p$ norm on $\mathbb{R}^d$ ($p \in [1, \infty]$), and let $f : \mathbb{R}^d \to \mathbb{R}^Y$ be a multiclass score function. Fix $x \in \mathbb{R}^d$, a class $a \in Y$, and a radius $R_0 > 0$. Suppose that for every $j \in Y \setminus \{a\}$, $f_a(x) > f_j(x)$ and the margin function $g_j(z) = f_a(z) - f_j(z)$ is $L_{a, j}$-Lipschitz with respect to $\|\cdot\|_p$ on the open ball $B_p(x, R_0)$ with $L_{a, j} > 0$.

Define the **Lipschitz-margin certified radius**

$$
R = \min\left(R_0,\; \min_{j \in Y \setminus \{a\}} \frac{f_a(x) - f_j(x)}{L_{a, j}}\right) > 0.
$$

Then for every perturbed input $x' \in \mathbb{R}^d$ with $\|x' - x\|_p < R$ and every $j \in Y \setminus \{a\}$, we have $f_a(x') > f_j(x')$, so $a$ remains the unique argmax class on $B_p(x, R)$. In particular, if $f$ has global $\ell_2$-Lipschitz constant $L > 0$, then $L_{a, j} \le \sqrt{2}\, L$ for all $j \ne a$, giving the global certificate $R = (f_a(x) - \max_{j \ne a} f_j(x)) / (\sqrt{2}\, L)$.

**Proof.** For any $x' \in B_p(x, R)$ and $j \ne a$, $|g_j(x') - g_j(x)| \le L_{a, j} \|x' - x\|_p < L_{a, j} R \le f_a(x) - f_j(x) = g_j(x)$, hence $g_j(x') = f_a(x') - f_j(x') > 0$.

## Depends on

- [LipSDP semidefinite certification of neural-network Lipschitz constants](lipsdp-semidefinite-lipschitz-certification.md)

## Proof depends on

- [LipSDP semidefinite certification of neural-network Lipschitz constants](lipsdp-semidefinite-lipschitz-certification.md)

## Background

- [Adversarial robust risk and Lipschitz-margin certificates](../adversarial-robust-risk-and-lipschitz-margin-certificates.md): robust 0-1 risk and Lipschitz-margin overview

## Sources

- M. Hein and M. Andriushchenko, *Formal guarantees on the robustness of a classifier against adversarial manipulation*, Advances in Neural Information Processing Systems 30 (NeurIPS 2017), 2266–2276, Theorem 2.1. <https://proceedings.neurips.cc/paper/2017/hash/e077e1a544eec4f0307cf5c3c721d944-Abstract.html>
