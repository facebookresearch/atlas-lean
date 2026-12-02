# Unique labor allocation with unit scale-trade elasticity

In the [multi-industry gravity model with industry-level economies of scale](multi-industry-gravity-model-with-scale-economies.md), fix an industry $k$ with $\alpha_k = 1$ and wages $w \in (0, \infty)^N$, and consider allocations $L_k \ne 0$, for which the trade shares are defined. Write $\varepsilon = \varepsilon_k$.

**Theorem.** If the $N \times N$ matrix $\bigl(\tau_{ni,k}^{-\varepsilon}\bigr)_{n,i}$ is nonsingular, the set $\mathcal L_k(w)$ of equilibrium labor allocations has exactly one element.

**Proof.** Write $x_i = w_iL_{i,k}$, $a_{ni} = S_{i,k}(w_i\tau_{ni,k})^{-\varepsilon}w_i^{-1} > 0$, $b_n = \beta_{n,k}w_n\bar L_n > 0$, $B = \sum_nb_n > 0$ and $\varphi_n(x) = \sum_la_{nl}x_l$. With $\alpha_k = 1$,

$$\lambda_{ni,k}/L_{i,k} = S_{i,k}(w_i\tau_{ni,k})^{-\varepsilon}/\varphi_n(x),$$

which stays defined at $L_{i,k} = 0$, so for every allocation $L_k \ne 0$

$$\frac{G_{i,k}}{w_i} = g_i(x) := 1 - \sum_n\frac{b_na_{ni}}{\varphi_n(x)}.$$

The matrix $A = (a_{ni})$ is the given matrix times the diagonal matrix with entries $S_{i,k}w_i^{-\varepsilon-1} > 0$, so it is nonsingular.

*A convex potential.* Let $D = \{x \in \mathbb R^N : \varphi_n(x) > 0 \text{ for all } n\}$, an open convex set containing $C = \{x \ge 0 : x \ne 0\}$, and on $D$ let $F(x) = \sum_ix_i - \sum_nb_n\ln\varphi_n(x)$. Then $F$ is differentiable with $\partial F/\partial x_i = g_i(x)$, and

$$\sum_ix_ig_i(x) = \sum_ix_i - \sum_nb_n\frac{\varphi_n(x)}{\varphi_n(x)} = \sum_ix_i - B.$$

Each $-\ln\varphi_n$ is convex on $D$, so $F$ is convex. If $x \ne y$ in $D$, then $Ax \ne Ay$ because $A$ is nonsingular, so $\varphi_n(x) \ne \varphi_n(y)$ for some $n$; since $-\ln$ is strictly convex on $(0, \infty)$, $F$ is strictly convex on $D$.

*Equilibria lie on a simplex.* An equilibrium is an $x \in C$ with $g_i(x) \ge 0$ and $x_ig_i(x) = 0$ for all $i$. Then $\sum_ix_ig_i(x) = 0$, so $\sum_ix_i = B$, and $x$ lies in $\Gamma = \{x \ge 0 : \sum_ix_i = B\} \subset C$.

*Equilibria are the minimizers of $F$ on $\Gamma$.* If $x \in \Gamma$ is an equilibrium and $y \in \Gamma$, convexity of the differentiable function $F$ on $D$ gives

$$F(y) \ge F(x) + \sum_ig_i(x)(y_i - x_i) = F(x) + \sum_ig_i(x)y_i \ge F(x).$$

Conversely, let $x$ minimize $F$ on $\Gamma$. For $i$ with $x_i > 0$ and any $j$, the points $x + s(e_j - e_i)$, $0 \le s \le x_i$, lie in $\Gamma$, so the right derivative at $s = 0$, $g_j(x) - g_i(x)$, is nonnegative. Hence $g_i(x) = c := \min_jg_j(x)$ whenever $x_i > 0$, and $g_j(x) \ge c$ for every $j$. By the identity above, $0 = \sum_ix_ig_i(x) = cB$, so $c = 0$, and $x$ is an equilibrium.

*Existence and uniqueness.* $\Gamma$ is nonempty (it contains $Be_1$), closed and bounded in $\mathbb R^N$, hence compact by the Heine–Borel theorem, and $F$ is continuous on $\Gamma \subset D$; by the extreme value theorem applied to $-F$, $F$ attains its minimum on $\Gamma$. Two different minimizers $x, y$ would give $F\bigl(\tfrac12(x + y)\bigr) < \tfrac12F(x) + \tfrac12F(y)$ with $\tfrac12(x + y) \in \Gamma$, which is impossible. So there is exactly one equilibrium $x$, and $L_{i,k} = x_i/w_i$.

## Depends on

- [Multi-industry gravity model with industry-level economies of scale](multi-industry-gravity-model-with-scale-economies.md)

## Proof depends on

- [Heine–Borel theorem](../../../Topology/metric-spaces/heine-borel.md)
- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)

## Sources

- K. Kucheryavyy, G. Lyn and A. Rodríguez-Clare, "Grounded by gravity: a well-behaved trade model with industry-level economies of scale", *American Economic Journal: Macroeconomics* 15(2):372–412, 2023, <https://doi.org/10.1257/mac.20190156>: Section III.A, Proposition 1, case (b) ($\alpha_k = 1$ with the matrix $\{\tau_{ni,k}^{-\varepsilon_k}\}$ nonsingular), and its proof in Appendix B (the potential (B5), Lemma 1 for $\alpha = 1$ and Lemma 3 with the problem (B6)). The page obtains the sign of the multiplier from the identity $\sum_ix_ig_i = \sum_ix_i - B$ in place of the source's "after some manipulations". (Read in the published version.)
- Not stated here: Proposition 1's remark that for $\alpha_k = 1$ the unique allocation may be interior or a corner allocation, and its case $\alpha_k > 1$.
