# Unique interior labor allocation when scale effects are weak

In the [multi-industry gravity model with industry-level economies of scale](multi-industry-gravity-model-with-scale-economies.md), fix an industry $k$ and wages $w \in (0, \infty)^N$, and consider allocations $L_k \ne 0$, for which the trade shares are defined. Write $\alpha = \alpha_k$, $\varepsilon = \varepsilon_k$, and use the convention $0^0 = 1$ when $\alpha = 0$.

**Theorem.** If $0 \le \alpha < 1$, the set $\mathcal L_k(w)$ of equilibrium labor allocations has exactly one element, and it is interior.

**Proof.** Write $x_i = w_iL_{i,k}$, $a_{ni} = S_{i,k}(w_i\tau_{ni,k})^{-\varepsilon}w_i^{-\alpha} > 0$, $b_n = \beta_{n,k}w_n\bar L_n > 0$ and $B = \sum_n b_n > 0$. Then $\lambda_{ni,k} = a_{ni}x_i^{\alpha}/\varphi_n(x)$ with $\varphi_n(x) = \sum_l a_{nl}x_l^{\alpha}$, and for $x_i > 0$

$$\frac{G_{i,k}}{w_i} = g_i(x) := 1 - \sum_n\frac{b_n a_{ni}x_i^{\alpha-1}}{\varphi_n(x)}.$$

*Equilibria are interior.* Let $x \ge 0$, $x \ne 0$, with $x_i = 0$. Then $\varphi_n(x) \ge a_{nl}x_l^{\alpha} > 0$ for some $l$ with $x_l > 0$ (all $n$), and $\varphi_n$ stays bounded away from $0$ as $x_i$ varies near $0$; since $\alpha - 1 < 0$, $x_i^{\alpha-1} \to +\infty$ as $x_i \to 0^+$, so $G_{i,k} \to -\infty$ and the condition $G_{i,k} \ge 0$ fails. Hence every equilibrium allocation is interior, and an interior allocation is an equilibrium exactly when $g_i(x) = 0$ for all $i$.

*The case $\alpha = 0$.* Then $\varphi_n$ and $\lambda_{ni,k}$ do not depend on $x$, and $g_i(x) = 1 - c_i/x_i$ with $c_i = \sum_n b_na_{ni}/\varphi_n > 0$; so the only equilibrium is $x_i = c_i$, that is $L_{i,k} = c_i/w_i$.

*A potential for $0 < \alpha < 1$.* On $(0, \infty)^N$ let $F(x) = \alpha\sum_i x_i - \sum_n b_n\ln\varphi_n(x)$. Then

$$\partial F/\partial x_i = \alpha - \sum_n b_n\alpha a_{ni}x_i^{\alpha-1}/\varphi_n(x) = \alpha g_i(x),$$

so the interior equilibria are exactly the critical points of $F$. $F$ extends continuously to $C = \{x \ge 0 : x \ne 0\}$, where every $\varphi_n > 0$. On $C$ each $\varphi_n$ is strictly concave: $t \mapsto t^{\alpha}$ is strictly concave on $[0, \infty)$, all $a_{nl} > 0$, and $x \ne y$ differ in some coordinate. Since $\ln$ is strictly increasing and concave, $\ln\varphi_n$ is strictly concave, so $F$ is strictly convex on $C$.

*Uniqueness.* If $x \ne y$ were two critical points of $F$ in $(0, \infty)^N$, strict convexity would give $F(y) > F(x) + \nabla F(x)\cdot(y - x) = F(x)$ and likewise $F(x) > F(y)$, which is impossible.

*Existence.* The simplex $\Gamma = \{x \ge 0 : \sum_ix_i = B\}$ is nonempty (it contains $Be_1$), closed and bounded in $\mathbb R^N$, hence compact by the Heine–Borel theorem, lies in $C$, and $F$ is continuous on it, so by the extreme value theorem applied to $-F$, $F$ attains its minimum on $\Gamma$ at some $x^*$. Suppose $x^*_1 = 0$, and pick $j$ with $x^*_j > 0$. Along $x(s) = x^* + s(e_1 - e_j)$, $0 \le s \le x^*_j$, which stays in $\Gamma$,

$$\frac{d}{ds}\varphi_n(x(s)) = \alpha a_{n1}s^{\alpha-1} - \alpha a_{nj}(x^*_j - s)^{\alpha-1}$$

for $0 < s < x^*_j$, which is positive for all small $s > 0$ because $s^{\alpha-1} \to +\infty$. By the mean value theorem and continuity at $s = 0$, $\varphi_n(x(s)) > \varphi_n(x^*)$ for small $s > 0$ and every $n$, while $\sum_ix_i(s) = B$; so $F(x(s)) < F(x^*)$, a contradiction. Hence $x^* \in (0, \infty)^N$. For $i \ne j$, the points $x^* + s(e_i - e_j)$ lie in $\Gamma$ for all small $|s|$, so the one-variable function $s \mapsto F(x^* + s(e_i - e_j))$ has an interior minimum at $s = 0$ and its derivative there vanishes: $\partial_iF(x^*) = \partial_jF(x^*)$. Thus $g_i(x^*) = c$ for all $i$, for some $c$. Finally, for every $x \in (0, \infty)^N$,

$$\sum_ix_ig_i(x) = \sum_ix_i - \sum_nb_n\sum_i\frac{a_{ni}x_i^{\alpha}}{\varphi_n(x)} = \sum_ix_i - B,$$

which vanishes on $\Gamma$; so $cB = 0$, $c = 0$, and $x^*$ is an interior equilibrium. With $L_{i,k} = x^*_i/w_i$ this proves the theorem.

## Depends on

- [Multi-industry gravity model with industry-level economies of scale](multi-industry-gravity-model-with-scale-economies.md)

## Proof depends on

- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)
- [Heine–Borel theorem](../../../Topology/metric-spaces/heine-borel.md)
- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)

## Sources

- K. Kucheryavyy, G. Lyn and A. Rodríguez-Clare, "Grounded by gravity: a well-behaved trade model with industry-level economies of scale", *American Economic Journal: Macroeconomics* 15(2):372–412, 2023, <https://doi.org/10.1257/mac.20190156>: Section III.A, Proposition 1 (the case $0 \le \alpha_k < 1$), and its proof in Appendix B (the change of variables $x_i = w_iL_{i,k}$, the potential (B5) and Lemmas 1–3). The page shows uniqueness through the unconstrained critical points of the strictly convex potential instead of the source's constrained first-order conditions (B7)–(B8), and obtains $c = 0$ from the identity $\sum_ix_ig_i = \sum_ix_i - B$. (Read in the published version.)
- The cases $\alpha_k = 1$ (with the non-singularity condition on trade costs) and $\alpha_k > 1$ of Proposition 1 are not stated here.
