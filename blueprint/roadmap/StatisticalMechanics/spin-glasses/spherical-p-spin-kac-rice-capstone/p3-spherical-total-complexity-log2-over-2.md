# Worked total complexity Sigma_3 = (1/2) log 2 for the spherical 3-spin model

Evaluating the Auffinger–Ben Arous–Černý complexity at $p = 3$ gives threshold energy $E_\infty(3) = 2\sqrt{2/3}$ and strictly positive total exponential complexity $\Sigma_3 = \frac{1}{2}\log(3 - 1) = \frac{1}{2}\log 2 > 0$, showing exponentially many stationary points.

Consider the pure spherical $3$-spin Hamiltonian $H_{N, 3}(\sigma) = N^{-1} \sum_{i,j,k=1}^N J_{ijk} \sigma_i \sigma_j \sigma_k$ on $S^{N-1}(\sqrt{N})$ with i.i.d. standard Gaussian couplings $J_{ijk} \sim \mathcal{N}(0, 1)$.

**Theorem (Worked total annealed complexity for $p = 3$).**

1. (Threshold energy and exact piecewise complexity.) At $p = 3$, the threshold energy is

$$
E_\infty(3) = 2\sqrt{\frac{3 - 1}{3}} = 2\sqrt{\frac{2}{3}} = \sqrt{\frac{8}{3}} \approx 1.632993,
$$

the quadratic coefficient is $\frac{p - 2}{4(p - 1)} = \frac{1}{8}$, and the cumulative total annealed complexity $\Theta_3(u) = \lim_{N \to \infty} N^{-1} \log \mathbb{E}[\operatorname{Crt}_N((-\infty, u))]$ is

$$
\Theta_3(u) = \begin{cases}
\dfrac{1}{2}\log 2 - \dfrac{1}{8}\, u^2 - I_1(u), & u \le -2\sqrt{2/3}, \\[8pt]
\dfrac{1}{2}\log 2 - \dfrac{1}{8}\, u^2, & -2\sqrt{2/3} \le u \le 0, \\[8pt]
\dfrac{1}{2}\log 2, & u \ge 0,
\end{cases}
$$

where $I_1(u) = -\frac{3}{8} u \sqrt{u^2 - \frac{8}{3}} - \log\bigl(-u + \sqrt{u^2 - \frac{8}{3}}\bigr) + \frac{1}{2}\log\frac{8}{3}$ for $u \le -2\sqrt{2/3}$.

2. (Strictly positive total complexity $\Sigma_3 = \frac{1}{2}\log 2$.) Taking $B = \mathbb{R}$ (equivalently $u \to +\infty$, where the Gaussian factor $e^{-N x^2 / 6}$ peaks at $x = 0$ inside the semicircle bulk $[-\sqrt{2}, \sqrt{2}]$), the total annealed complexity of all stationary points is

$$
\Sigma_3 := \lim_{N \to \infty} \frac{1}{N} \log \mathbb{E}\bigl[\operatorname{Crt}_N(\mathbb{R})\bigr] = \frac{1}{2}\log(3 - 1) = \frac{1}{2}\log 2 \approx 0.346574 > 0.
$$

Thus $\mathbb{E}[\operatorname{Crt}_N(\mathbb{R})] = 2^{N/2 + o(N)}$ grows exponentially in $N$: the overwhelming majority of critical points are extensive-index saddle points concentrated near energy density $u = 0$, where $\Theta_3(0) = \frac{1}{2}\log 2$.

3. (Energy-density complexity at the threshold.) At the threshold energy $u = -E_\infty(3) = -2\sqrt{2/3}$, $I_1(-E_\infty(3)) = 0$ and $\frac{1}{8} E_\infty(3)^2 = \frac{1}{3}$, so

$$
\Theta_3\bigl(-E_\infty(3)\bigr) = \frac{1}{2}\log 2 - \frac{1}{3} \approx 0.013240 > 0.
$$

## Depends on

- [Auffinger–Ben Arous–Černý exact finite-N complexity identities](../kac-rice-and-random-landscapes/auffinger-ben-arous-cerny-exact-finite-n-formula.md): exact finite-$N$ integral for $\mathbb{E}[\mathrm{Crt}_N(B)]$
- [Auffinger–Ben Arous–Černý annealed complexity of spherical p-spin glasses](../kac-rice-and-random-landscapes/auffinger-ben-arous-cerny-annealed-complexity.md): general pure $p$-spin complexity formula $\Theta_p(u)$

## Proof depends on

- [Auffinger–Ben Arous–Černý annealed complexity of spherical p-spin glasses](../kac-rice-and-random-landscapes/auffinger-ben-arous-cerny-annealed-complexity.md): direct substitution of $p = 3$ into $E_\infty(p)$, $\frac{p-2}{4(p-1)}$, and $\Theta_p(u)$
- [Auffinger–Ben Arous–Černý exact finite-N complexity identities](../kac-rice-and-random-landscapes/auffinger-ben-arous-cerny-exact-finite-n-formula.md): evaluation at $B = \mathbb{R}$ showing saddle peak at $x = 0$ with factor $(3 - 1)^{N/2} = 2^{N/2}$

## Sources

- A. Auffinger, G. Ben Arous, and J. Černý, "Random Matrices and Complexity of Spin Glasses", *Communications on Pure and Applied Mathematics* 66 (2013), 165–201, Theorems 2.2 and 2.8, Remark 2.9, and Figure 1, [doi:10.1002/cpa.21422](https://doi.org/10.1002/cpa.21422).
