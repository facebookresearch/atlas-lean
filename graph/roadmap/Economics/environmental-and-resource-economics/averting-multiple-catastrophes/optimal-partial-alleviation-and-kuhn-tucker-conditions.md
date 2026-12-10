# Optimal partial alleviation: the Kuhn–Tucker conditions

In the [multiple-catastrophe model](multiple-catastrophe-model-and-willingness-to-pay.md), with $\eta > 1$ and $\delta - \kappa(1-\eta) > 0$, *alleviating catastrophe $j$ by probability $p_j \in [0, 1]$* replaces its arrival rate $\lambda_j$ by $(1 - p_j)\lambda_j$ and leaves everything else unchanged, as in [willingness to pay to make a catastrophe less likely](willingness-to-pay-to-make-a-catastrophe-less-likely.md). For each type $j$ a cost function $\tau_j : [0, 1] \to [0, 1)$ gives the permanent fraction of consumption paid to alleviate $j$ by $p$, so alleviating every $j$ by $p_j$ multiplies consumption permanently by $\prod_j (1 - \tau_j(p_j))$. As on the model page, $B_j = (1 - w_j)^{1-\eta} - 1$; put

$$
K_j(p) = (1 - \tau_j(p))^{1-\eta} - 1, \qquad k_j(p) = \log\big(1 + K_j(p)\big), \qquad F(p) = \log\Big(1 + \sum_{j=1}^N p_j B_j\Big) - \sum_{j=1}^N k_j(p_j)
$$

for $p = (p_1, \dots, p_N) \in [0, 1]^N$. Here $B_j \ge 0$ and $K_j(p) \ge 0$ because $\eta > 1$.

**Theorem.**

1. For $p \in [0, 1]^N$, welfare after alleviating each $j$ by $p_j$ and paying the costs $\tau_j(p_j)$ is

    $$
    \frac{\prod_{j} \big(1 + K_j(p_j)\big)}{(1-\eta)\big(\delta - \kappa(1-\eta)\big)\big(1 + \sum_{j} p_j B_j\big)} .
    $$

    Hence $p$ maximizes this welfare over $[0, 1]^N$ if and only if it maximizes $F$ over $[0, 1]^N$.

2. Suppose every $k_j$ is convex on $[0, 1]$ and differentiable there, with one-sided derivatives at $0$ and $1$. Then $F$ is concave, and $p^\ast \in [0, 1]^N$ maximizes $F$ if and only if for every $j$ there are $\gamma_j \ge 0$ and $\mu_j \ge 0$ with

    $$
    \frac{B_j}{1 + \sum_i p^\ast_i B_i} - k_j'(p^\ast_j) = \gamma_j - \mu_j, \qquad \gamma_j (p^\ast_j - 1) = 0, \qquad \mu_j\, p^\ast_j = 0.
    $$


**Proof.** *Part 1.* Write $D = \delta - \kappa(1-\eta) > 0$. For a type with $\lambda_j > 0$ the model page gives $M_j = \mathbb{E}\, e^{(\eta-1)\varphi_{j,1}} \in [1, \infty)$; put $A_j = \lambda_j (M_j - 1) \ge 0$, and $A_j = 0$ when $\lambda_j = 0$ (a term with $\lambda_j = 0$ is $0$). The term of type $j$ in $\kappa(1-\eta)$ is $A_j$, and alleviating $j$ by $p_j$ turns it into $(1 - p_j) A_j$. So after alleviating by $p$ the welfare-relevant quantity is $\delta - \kappa_p(1-\eta) = D + \sum_j p_j A_j \ge D > 0$, and by the model page's welfare formula and its rule that multiplying consumption permanently by $a > 0$ multiplies welfare by $a^{1-\eta}$, welfare after alleviation and payment is

$$
\frac{\prod_j (1 - \tau_j(p_j))^{1-\eta}}{(1-\eta)\big(D + \sum_j p_j A_j\big)} .
$$

Eliminating type $j$ alone gives $\delta - \kappa^{(j)}(1-\eta) = D + A_j$, so the defining equation of $w_j$ on the model page gives $(1 - w_j)^{1-\eta} = (D + A_j)/D$, that is $B_j = A_j / D$. Hence $D + \sum_j p_j A_j = D\big(1 + \sum_j p_j B_j\big)$, and $(1 - \tau_j(p_j))^{1-\eta} = 1 + K_j(p_j)$ gives the formula. Since $(1-\eta) D < 0$, welfare is the negative number

$$
-\prod_j (1 + K_j(p_j)) \big/ \big((\eta - 1) D (1 + \sum_j p_j B_j)\big).
$$

It is largest exactly when the positive ratio $(1 + \sum_j p_j B_j)/\prod_j (1 + K_j(p_j))$ is largest, which is exactly when its logarithm $F(p)$ is largest.

*Part 2.* The function $s \mapsto \log(1 + s)$ is concave on $[0, \infty)$, and $p \mapsto \sum_j p_j B_j \ge 0$ is affine, so the first term of $F$ is concave. Each $-k_j(p_j)$ is concave, so $F$ is concave. For $p \in [0, 1]^N$ put

$$
d_j(p) = \frac{B_j}{1 + \sum_i p_i B_i} - k_j'(p_j).
$$

With the other coordinates fixed, $\phi_j(s) = F(p_1, \dots, s, \dots, p_N)$ is differentiable on $[0, 1]$ (one-sided at the endpoints) with $\phi_j'(p_j) = d_j(p)$.

The multiplier condition at $p^\ast$ is equivalent to the coordinate condition: for every $j$, $d_j(p^\ast) \le 0$ if $p^\ast_j < 1$ and $d_j(p^\ast) \ge 0$ if $p^\ast_j > 0$. Indeed, given multipliers, $p^\ast_j < 1$ forces $\gamma_j = 0$, so $d_j = -\mu_j \le 0$, and $p^\ast_j > 0$ forces $\mu_j = 0$, so $d_j = \gamma_j \ge 0$. Conversely, given the coordinate condition, $\gamma_j = \max(d_j(p^\ast), 0)$ and $\mu_j = \max(-d_j(p^\ast), 0)$ satisfy the multiplier condition: $\gamma_j > 0$ only when $d_j > 0$, which forces $p^\ast_j = 1$, and $\mu_j > 0$ only when $d_j < 0$, which forces $p^\ast_j = 0$.

*Necessity.* Let $p^\ast$ maximize $F$. If $p^\ast_j < 1$, then for $s \in (p^\ast_j, 1]$ the difference quotient $(\phi_j(s) - \phi_j(p^\ast_j))/(s - p^\ast_j)$ is $\le 0$, so its limit as $s \downarrow p^\ast_j$, namely $d_j(p^\ast)$, is $\le 0$. If $p^\ast_j > 0$, the quotients for $s \in [0, p^\ast_j)$ are $\ge 0$, so $d_j(p^\ast) \ge 0$. This proof of necessity does not use convexity.

*Sufficiency.* Let $p^\ast$ satisfy the coordinate condition and let $p \in [0, 1]^N$. The function $g(t) = F(p^\ast + t(p - p^\ast))$, $t \in [0, 1]$, is concave. It has a right derivative at $0$:

$$
g'(0^+) = \sum_j d_j(p^\ast)\,(p_j - p^\ast_j).
$$

To see this, note that the logarithmic term is a differentiable function of the affine map $t \mapsto \sum_j (p^\ast_j + t(p_j - p^\ast_j)) B_j$, and each $k_j(p^\ast_j + t(p_j - p^\ast_j))$ has right derivative $k_j'(p^\ast_j)(p_j - p^\ast_j)$ at $t = 0$. When $p^\ast_j = 0$ the direction $p_j - p^\ast_j$ is $\ge 0$ and the right derivative of $k_j$ at $0$ is used; when $p^\ast_j = 1$ the direction is $\le 0$ and the left derivative at $1$ is used. Every term of the sum is $\le 0$. If $p_j > p^\ast_j$ then $p^\ast_j < 1$, so $d_j(p^\ast) \le 0$; if $p_j < p^\ast_j$ then $p^\ast_j > 0$, so $d_j(p^\ast) \ge 0$. Hence $g'(0^+) \le 0$. For $t \in (0, 1]$, concavity gives $g(t) \ge (1 - t) g(0) + t g(1)$, that is $(g(t) - g(0))/t \ge g(1) - g(0)$, and letting $t \downarrow 0$ gives $g(1) - g(0) \le g'(0^+) \le 0$. So $F(p) \le F(p^\ast)$.

Maximizing $(1 + \sum_j p_j B_j)/\prod_j (1 + K_j(p_j))$ is the partial-alleviation version of the all-or-nothing problem of [which catastrophes to avert](which-catastrophes-to-avert.md); $p_j B_j$ is the utility-based benefit of alleviating $j$ by $p_j$, as in [willingness to pay to make a catastrophe less likely](willingness-to-pay-to-make-a-catastrophe-less-likely.md).

## Depends on

- [Multiple-catastrophe consumption model and willingness to pay](multiple-catastrophe-model-and-willingness-to-pay.md)
- [Willingness to pay to make a catastrophe less likely](willingness-to-pay-to-make-a-catastrophe-less-likely.md)

## Proof depends on

None.

## Sources

- I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of Scylla and Charybdis", *American Economic Review* 105(10):2947–2985, 2015, <https://doi.org/10.1257/aer.20140806>; author's final accepted version (LSE Research Online), Section IV.A.2 (Optimal Partial Alleviation): the cost functions $\tau_i(p)$, $K_i(p)$ and $k_i(p)$, the optimization problem and its logarithmic form, the convexity assumption, and the Kuhn–Tucker conditions with multipliers $\gamma_j$ and $\mu_j$ (accepted manuscript, PDF pages 25–26, printed pages 23–24).
