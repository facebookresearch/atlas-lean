# Worked spurious local-minima complexity band for the spherical 3-spin model

In the pure spherical $3$-spin model, local minima occur with strictly positive exponential complexity $\Theta_{0,3}(u) > 0$ throughout the band $(-E_0(3), -E_\infty(3)]$, reaching $\frac{1}{2}\log 2 - \frac{1}{3} > 0$ at $-E_\infty(3) = -2\sqrt{2/3}$.

Consider the pure spherical $3$-spin Hamiltonian $H_{N, 3}$ on $S^{N-1}(\sqrt{N})$ and its index-$0$ (local minima) counter $\operatorname{Crt}_{N, 0}(u) = \operatorname{Crt}_{N, 0}((-\infty, u))$.

**Theorem (Worked $p = 3$ local-minima complexity and spurious minima band).**

1. (Exact index-$0$ complexity for $p = 3$.) Specializing the Auffinger–Ben Arous–Černý index-$k$ complexity $\Theta_{k, p}(u)$ to $p = 3$ and $k = 0$ gives

$$
\Theta_{0, 3}(u) = \lim_{N \to \infty} \frac{1}{N} \log \mathbb{E}\bigl[\operatorname{Crt}_{N, 0}(u)\bigr] = \begin{cases}
\dfrac{1}{2}\log 2 - \dfrac{1}{8}\, u^2 - I_1(u), & u \le -2\sqrt{2/3}, \\[8pt]
\dfrac{1}{2}\log 2 - \dfrac{1}{3}, & u \ge -2\sqrt{2/3}.
\end{cases}
$$

2. (Strict positivity of spurious local minima.) Since $\log 2 > \frac{2}{3}$ (indeed $2^3 = 8 > e^2 \approx 7.389056$), the total local-minima complexity is strictly positive:

$$
\Sigma_{3, \min} := \Theta_{0, 3}(+\infty) = \Theta_{0, 3}\bigl(-E_\infty(3)\bigr) = \frac{1}{2}\log 2 - \frac{1}{3} \approx 0.01324026 > 0.
$$

3. (Ground-state energy $-E_0(3)$ and strict band of spurious local minima.) Because $\Theta_{0, 3}$ is continuous and strictly increasing on $(-\infty, -E_\infty(3)]$ with $\lim_{u \to -\infty} \Theta_{0, 3}(u) = -\infty$ and $\Theta_{0, 3}(-E_\infty(3)) > 0$, there is a unique root $-E_0(3) < -E_\infty(3)$ solving $\Theta_{0, 3}(-E_0(3)) = 0$, numerically

$$
E_0(3) \approx 1.656998 > E_\infty(3) = 2\sqrt{\frac{2}{3}} \approx 1.632993.
$$

Combining Subag's second-moment concentration theorem for $\operatorname{Crt}_N(u)$ with ABC Theorem 2.17(a) and Corollary 2.18 gives $\operatorname{Crt}_{N, 0}(u) / \mathbb{E}[\operatorname{Crt}_{N, 0}(u)] \to 1$ in probability for all $u \in (-E_0(3), -E_\infty(3))$. Since strict monotonicity $\Theta_{0, 3}(a) < \Theta_{0, 3}(b)$ implies $\operatorname{Crt}_{N, 0}((-\infty, a]) = o_{\mathbb{P}}(\operatorname{Crt}_{N, 0}((-\infty, b)))$, for every open interval $(a, b) \subset (-E_0(3), -E_\infty(3))$ the quenched count $\operatorname{Crt}_{N, 0}((a, b)) = \operatorname{Crt}_{N, 0}(b) - \operatorname{Crt}_{N, 0}((-\infty, a])$ satisfies $N^{-1} \log \operatorname{Crt}_{N, 0}((a, b)) \to \Theta_{0, 3}(b) > 0$ in probability: the energy band $(-E_0(3), -E_\infty(3))$ contains exponentially many *spurious local minima* strictly separated from the global ground state $-E_0(3)$, while local minima above $-E_\infty(3) + \varepsilon$ have probability $O(e^{-c N^2})$.

## Depends on

- [Auffinger–Ben Arous–Černý annealed complexity of spherical p-spin glasses](../kac-rice-and-random-landscapes/auffinger-ben-arous-cerny-annealed-complexity.md): index-$k$ annealed complexity $\Theta_{k,p}(u)$ and ground-state threshold $-E_0(p)$
- [Worked total complexity Sigma_3 = (1/2) log 2 for the spherical 3-spin model](p3-spherical-total-complexity-log2-over-2.md): evaluated $p = 3$ threshold energy $E_\infty(3) = 2\sqrt{2/3}$ and $\Theta_3(-E_\infty(3)) = \frac{1}{2}\log 2 - \frac{1}{3}$
- [Subag's second-moment quenched complexity matching](../kac-rice-and-random-landscapes/subag-quenched-complexity-concentration.md): quenched concentration of $\mathrm{Crt}_{N,0}(u)$ for $u \in (-E_0(3), -E_\infty(3))$

## Proof depends on

- [Auffinger–Ben Arous–Černý annealed complexity of spherical p-spin glasses](../kac-rice-and-random-landscapes/auffinger-ben-arous-cerny-annealed-complexity.md): evaluation of $\Theta_{0,3}(u)$ and strict monotonicity on $(-\infty, -E_\infty(3)]$
- [Worked total complexity Sigma_3 = (1/2) log 2 for the spherical 3-spin model](p3-spherical-total-complexity-log2-over-2.md): elementary inequality $2^3 = 8 > e^2$ proving $\frac{1}{2}\log 2 - \frac{1}{3} > 0$
- [Subag's second-moment quenched complexity matching](../kac-rice-and-random-landscapes/subag-quenched-complexity-concentration.md): upgrading annealed $\Theta_{0,3}(u) > 0$ to typical quenched counts on $(a, b) \subset (-E_0(3), -E_\infty(3))$

## Sources

- A. Auffinger, G. Ben Arous, and J. Černý, "Random Matrices and Complexity of Spin Glasses", *Communications on Pure and Applied Mathematics* 66 (2013), 165–201, Theorems 2.5, 2.15, and 2.17(a), Corollary 2.18, Remark 2.9, and Figure 1, [doi:10.1002/cpa.21422](https://doi.org/10.1002/cpa.21422).
- E. Subag, "The complexity of spherical $p$-spin models—A second moment approach", *The Annals of Probability* 45 (2017), 3385–3450, Theorem 1 and Corollary 2, [doi:10.1214/16-AOP1139](https://doi.org/10.1214/16-AOP1139).
