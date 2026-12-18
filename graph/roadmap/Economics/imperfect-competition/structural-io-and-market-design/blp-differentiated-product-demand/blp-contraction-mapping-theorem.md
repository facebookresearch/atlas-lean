# BLP contraction mapping theorem for demand inversion

The BLP market-share inversion operator $T$ has a unique fixed point in $\mathbb{R}^J$, and its upper-truncated version $\tilde{T}_j(\delta) = \min\{T_j(\delta), \bar{\delta}\}$ is a supremum-norm contraction on a compact box $[\underline{\delta}, \bar{\delta}]^J$ converging geometrically to that unique fixed point.

Let $T : \mathbb{R}^J \to \mathbb{R}^J$ be the [BLP market-share inversion operator](blp-contraction-mapping-operator.md) for a fixed $\theta_2$ satisfying $\int \exp(\mu_{ij})\, dP_\nu < \infty$ for all $j$, and an observed share vector $s^{\mathrm{obs}} \in \Delta_{++}^J$.

**Theorem (Berry–Levinsohn–Pakes 1995, Appendix I).**

1. **Monotonicity and strict sub-unit row sums:** For every $\delta \in \mathbb{R}^J$ and all $j, k \in \{1, \dots, J\}$, $\partial T_j / \partial \delta_k > 0$ and

    $$
    \sum_{k=1}^{J} \frac{\partial T_j}{\partial \delta_k}(\delta) = 1 - \frac{1}{s_j(\delta)} \int_{\mathbb{R}^D} s_{ij}(\delta, \nu) s_{i0}(\delta, \nu)\, dP_\nu(\nu) < 1.
    $$

2. **Truncated contraction and unique fixed point:** There exist finite bounds $\underline{\delta} < \bar{\delta}$ such that the upper-truncated operator $\tilde{T}_j(\delta) = \min\{T_j(\delta), \bar{\delta}\}$ ($j = 1, \dots, J$) maps the compact box $K = [\underline{\delta}, \bar{\delta}]^J$ into itself and is a supremum-norm contraction on $(K, \|\cdot\|_\infty)$ with modulus

    $$
    L_K = \sup_{\delta \in K} \max_{1 \le j \le J} \sum_{k=1}^{J} \frac{\partial T_j}{\partial \delta_k}(\delta) < 1.
    $$

    Moreover, the unique fixed point $\delta^* \in K$ of $\tilde{T}$ satisfies $\delta_j^* < \bar{\delta}$ for all $j$ and is the unique fixed point of the untruncated BLP operator $T$ in $\mathbb{R}^J$.

**Proof sketch.** Differentiating $\log s_j(\delta)$ yields strictly positive partial derivatives

$$
\frac{\partial T_j}{\partial \delta_j} = \frac{1}{s_j} \int s_{ij}^2\, dP_\nu > 0, \qquad \frac{\partial T_j}{\partial \delta_k} = \frac{1}{s_j} \int s_{ij} s_{ik}\, dP_\nu > 0 \quad (k \neq j).
$$

Summing over $k = 1, \dots, J$ gives $1 - s_j^{-1} \int s_{ij} s_{i0}\, dP_\nu < 1$ because $s_{i0} > 0$. Because $T_j(\delta)$ grows unboundedly along diagonal rays (e.g., plain logit with $s^{\mathrm{obs}} = (0.6, 0.1)$ has $T_1(b, b) > b$ for all $b$), BLP Appendix I chooses $\underline{\delta}$ below the infimum of $T_j(\delta)$ as all coordinates tend to $-\infty$,

$$
\underline{\delta} < \min_{1 \le j \le J} \Bigl(\log s_j^{\mathrm{obs}} - \log \int_{\mathbb{R}^D} e^{\mu_{ij}}\, dP_\nu(\nu_i)\Bigr),
$$

and truncates at a large $\bar{\delta}$ chosen so that no fixed point can attain $\bar{\delta}$ (since $s_0(\delta) \to 0 < s_0^{\mathrm{obs}}$ whenever any coordinate hits $\bar{\delta}$). Compactness gives $L_K < 1$, and Banach's contraction mapping theorem yields the unique fixed point $\delta^*$.

## Depends on

- [BLP market-share inversion operator](blp-contraction-mapping-operator.md)

## Proof depends on

- [BLP market-share inversion operator](blp-contraction-mapping-operator.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md)
- [Fixed points of maps whose iterates have null Lipschitz constants](../../../../Analysis/fixed-point-theory/exists-fixed-point-of-iterate-lipschitz.md)

## Sources

- Steven Berry, James Levinsohn, and Ariel Pakes, "Automobile Prices in Market Equilibrium", *Econometrica* 63(4):841–890, 1995, [doi:10.2307/2171802](https://doi.org/10.2307/2171802), Appendix I, Theorem (pp. 887–889).
