# Log curvature of a CES aggregate of productivities

Let $c_1, \dots, c_m \ge 0$ with $\sum_i c_i = 1$, let $\eta \ne 0$, and for $A \in \mathbb{R}^m_{>0}$ let

$$\log Y(A) = \frac{1}{\eta} \log \sum_{i=1}^m c_i A_i^{\eta}.$$

**Theorem.** With $s_i(A) = c_i A_i^{\eta} / \sum_k c_k A_k^{\eta}$, for all $i, j$,

$$\frac{\partial \log Y}{\partial \log A_i} = s_i, \qquad \frac{\partial^2 \log Y}{\partial \log A_j\, \partial \log A_i} = \eta\, s_i\, \bigl(\mathbf 1(i = j) - s_j\bigr).$$

At $A = (1, \dots, 1)$ these are $c_i$ and $\eta\, c_i (\mathbf 1(i = j) - c_j)$.

**Proof.** Write $a_i = \log A_i$ and $S = \sum_k c_k e^{\eta a_k} > 0$. Then $\log Y = \eta^{-1} \log S$ and $\partial S/\partial a_i = \eta\, c_i e^{\eta a_i}$, so $\partial \log Y/\partial a_i = c_i e^{\eta a_i}/S = s_i$.

Differentiating $s_i = c_i e^{\eta a_i}/S$ in $a_j$ gives

$$\frac{\partial s_i}{\partial a_j} = \eta\, s_i\, \mathbf 1(i = j) - s_i\, \frac{\eta\, c_j e^{\eta a_j}}{S} = \eta\, s_i\bigl(\mathbf 1(i=j) - s_j\bigr).$$

At $A = (1, \dots, 1)$, $S = 1$ and $s_i = c_i$. ∎

## Depends on

None.

## Proof depends on

None.

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Corollaries 1 and 2, whose second-order formulas are this computation for $\eta = \theta - 1$ and $\eta = (\theta - 1)/\theta$. Locators are to NBER Working Paper 23145, revised September 2018, pp. 26 and 34.
