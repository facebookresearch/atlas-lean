# Koksma–Hlawka inequality

This node is still to be broken down. It covers the deterministic error bound of quasi-Monte Carlo integration.

**Variation.** The following makes precise the synopsis of Vitali and Hardy–Krause variation in the source's end notes, which defers the full definitions to Owen (2005). For $k \ge 1$ and $g : [0,1]^k \to \mathbb{R}$, a *grid* is a choice of partitions $0 = t^{(j)}_0 < t^{(j)}_1 < \dots < t^{(j)}_{m_j} = 1$ of $[0,1]$, one for each coordinate $j = 1, \dots, k$; its cells are the boxes $R = \prod_{j=1}^k [t^{(j)}_{i_j - 1}, t^{(j)}_{i_j}]$. For a cell $R = \prod_j [\alpha_j, \beta_j]$ let $\Delta(g; R)$ be the alternating sum of $g$ over the $2^k$ vertices of $R$: the vertex taking $\beta_j$ in the coordinates $j \in e$ and $\alpha_j$ in the others gets the sign $(-1)^{k - |e|}$, for $e \subseteq \{1, \dots, k\}$. The *Vitali variation* of $g$ is $V_{\mathrm{Vit}}(g) = \sup \sum_R |\Delta(g; R)|$, the supremum over all grids of the sum over their cells. For $k = 1$ it is the usual total variation.

For $f : [0,1]^d \to \mathbb{R}$ and nonempty $u \subseteq \{1, \dots, d\}$, let $f_{\mathbf 1, u} : [0,1]^{|u|} \to \mathbb{R}$ be $f$ with the coordinates outside $u$ fixed at $1$: $f_{\mathbf 1,u}(x_u) = f(y)$ where $y_j = x_j$ for $j \in u$ and $y_j = 1$ otherwise. The *variation of $f$ in the sense of Hardy and Krause* is

$$V_{\mathrm{HK}}(f) = \sum_{\emptyset \ne u \subseteq \{1, \dots, d\}} V_{\mathrm{Vit}}(f_{\mathbf 1, u}) \in [0, \infty].$$

**Theorem** (Koksma–Hlawka inequality). Let $d \ge 1$, let $f : [0,1]^d \to \mathbb{R}$ be Riemann integrable with $V_{\mathrm{HK}}(f) < \infty$, and let $x_1, \dots, x_n \in [0,1]^d$. Then

$$\left| \frac1n \sum_{i=1}^n f(x_i) - \int_{[0,1]^d} f(x)\,dx \right| \le D_n^*(x_1, \dots, x_n)\, V_{\mathrm{HK}}(f),$$

where $D_n^*$ is the [star discrepancy](star-discrepancy.md). The bound is sharp: for given points and any $\gamma < 1$ there is an integrand for which the error exceeds $\gamma D_n^* V_{\mathrm{HK}}(f)$.

The source assumes only $V_{\mathrm{HK}}(f) < \infty$. Riemann integrability is listed so that the integral is the Riemann integral of the source's Theorem 15.3; it is no restriction if finite Hardy–Krause variation implies Riemann integrability, a fact the definition page of the expansion should record with a source before the hypothesis is dropped.

So for a low-discrepancy sequence and $V_{\mathrm{HK}}(f) < \infty$ the error is $O(n^{-1}(\log n)^d)$, hence $O(n^{-1+\epsilon})$ for every $\epsilon > 0$. Neither factor of the bound is usually computable, so it guides the design of point sets rather than giving a usable error estimate. Vitali's variation alone would not do: it vanishes for any $f$ that does not depend on one of its coordinates, which is why the Hardy–Krause variation adds the variations of all the anchored restrictions $f_{\mathbf 1, u}$.

## Expansion

A good expansion has the following pages. (1) A definition page for the Vitali and Hardy–Krause variations as above, with the facts the source records: $V_{\mathrm{Vit}}(g) \le \int |\partial^{1:k} g|$, with equality when the mixed partial derivative is continuous (Fréchet), and finiteness of $V_{\mathrm{HK}}$ does not depend on the anchor. (2) The one-dimensional identity of Owen's Theorem 15.1, $\frac1n\sum f(x_i) - \int_0^1 f = -\int_0^1 \delta(x) f'(x)\,dx$ for $f \in C^1[0,1]$, by integration and summation by parts, which gives the case $d = 1$ for continuously differentiable $f$. (3) The $d$-dimensional analogue, Zaremba's identity expressing the integration error as a sum over nonempty $u$ of integrals of the local discrepancy against the mixed differences of $f_{\mathbf 1,u}$, from which the inequality follows; this step needs a proof source with locators, such as Kuipers and Niederreiter, *Uniform Distribution of Sequences* (1974), which the source cites for a proof. (4) The sharpness statement as its own result.

## Depends on

- [Star discrepancy](star-discrepancy.md)

## Proof depends on

- [Star discrepancy](star-discrepancy.md)

## Sources

- A. B. Owen, *Practical Quasi-Monte Carlo Integration*, draft of January 2023, <https://artowen.su.domains/mc/practicalqmc.pdf>:
    - §15.4: Theorem 15.5 (Koksma–Hlawka inequality), with the attribution to Koksma (1943) for $d = 1$ and Hlawka (1961) for $d \ge 1$, the tightness remark, and the consequence for low-discrepancy sequences; Theorem 15.1 (the case $d = 1$, $f \in C^1$) with its proof;
    - Chapter 15 end notes, "Total variation", equations (15.28)–(15.31): the total variation on $[0,1]$, the synopsis of Vitali's variation (alternating sums over the cells of grids; full details in A. B. Owen, Multidimensional variation for quasi-Monte Carlo, in J. Fan and G. Li, eds., *International Conference on Statistics in honour of Professor Kai-Tai Fang's 65th birthday*, 2005, not opened here), the example showing why Vitali's variation alone is unsuitable, and $V_{\mathrm{HK}} = V_{\mathrm{HK},\mathbf 1}$ with anchor $\mathbf 1$.
