# Certified robustness radius from local Lipschitz constants and class margins

If a classifier's scores are continuously differentiable and each difference $f_a - f_j$ ($j \ne a$) has a gradient bound $L_{a, j} > 0$ in the dual norm on a closed ball around $x$, then the decision $a$ does not change on the closed ball of radius $\min(R_0, \min_{j \ne a} (f_a(x) - f_j(x)) / L_{a, j})$.

Let $d \ge 1$, let $Y$ be a finite label set with $|Y| \ge 2$, let $\|\cdot\|_p$ be an $\ell_p$ norm on $\mathbb{R}^d$ ($p \in [1, \infty]$), and let $f : \mathbb{R}^d \to \mathbb{R}^Y$ be a multiclass score function with continuously differentiable components, and let $q$ be the Hölder conjugate of $p$. Fix $x \in \mathbb{R}^d$, a class $a \in Y$, and a radius $R_0 > 0$. Suppose that for every $j \in Y \setminus \{a\}$, $f_a(x) > f_j(x)$ and $L_{a, j} \ge \max_{z \in B_p(x, R_0)} \|\nabla f_a(z) - \nabla f_j(z)\|_q$ with $L_{a, j} > 0$, where $B_p(x, R_0) = \{z : \|z - x\|_p \le R_0\}$.

Define the **Lipschitz-margin certified radius**

$$
R = \min\left(R_0,\; \min_{j \in Y \setminus \{a\}} \frac{f_a(x) - f_j(x)}{L_{a, j}}\right) > 0.
$$

Then for every $\delta \in \mathbb{R}^d$ with $\|\delta\|_p \le R$, $a = \arg\max_{j} f_j(x + \delta)$, that is, the decision does not change on $B_p(x, R)$.

**Proof.** Let $g_j = f_a - f_j$. For any $\delta$ with $\|\delta\|_p \le R$ and $j \ne a$, the segment from $x$ to $x + \delta$ lies in $B_p(x, R_0)$, so the mean value theorem and Hölder's inequality give $g_j(x + \delta) \ge g_j(x) - L_{a, j} \|\delta\|_p \ge g_j(x) - L_{a, j} R \ge 0$, hence $f_a(x + \delta) \ge f_j(x + \delta)$.

## Depends on

- [LipSDP semidefinite certification of neural-network Lipschitz constants](lipsdp-semidefinite-lipschitz-certification.md)

## Proof depends on

- [LipSDP semidefinite certification of neural-network Lipschitz constants](lipsdp-semidefinite-lipschitz-certification.md)

## Background

- [Adversarial robust risk and Lipschitz-margin certificates](../adversarial-robust-risk-and-lipschitz-margin-certificates.md): robust 0-1 risk and Lipschitz-margin overview

## Sources

- M. Hein and M. Andriushchenko, *Formal guarantees on the robustness of a classifier against adversarial manipulation*, Advances in Neural Information Processing Systems 30 (NeurIPS 2017), 2266–2276, Theorem 2.1. <https://proceedings.neurips.cc/paper/2017/hash/e077e1a544eec4f0307cf5c3c721d944-Abstract.html>
