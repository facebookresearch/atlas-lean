# Utility-based benefits of averting catastrophes add up

In the [multiple-catastrophe model](multiple-catastrophe-model-and-willingness-to-pay.md), with $\eta > 1$ and $\delta - \kappa(1-\eta) > 0$:

**Theorem.** For every set $S$ of catastrophe types,

$$
(1 - w_S)^{1-\eta} - 1 = \sum_{i \in S} \left[ (1 - w_i)^{1-\eta} - 1 \right],
$$

that is, the utility-based benefit of eliminating $S$ is $\sum_{i \in S} B_i$.

**Proof.** Since each type contributes its own additive term to the cumulant-generating function,

$$
\sum_{i \in S} \kappa^{(i)}(\theta) = (|S| - 1)\kappa(\theta) + \kappa^{(S)}(\theta).
$$

Evaluating at $\theta = 1 - \eta$, subtracting from $|S|\delta$ and dividing by $\delta - \kappa(1-\eta)$ gives $\sum_{i \in S}(1 - w_i)^{1-\eta} = (|S| - 1) + (1 - w_S)^{1-\eta}$ by the defining equation of willingness to pay.

**Corollary (subadditivity of willingness to pay).** Let $S$ and $T$ be disjoint sets of catastrophe types, with $B_S = (1 - w_S)^{1-\eta} - 1$ and likewise for $T$. Then

$$
w_{S \cup T} \le w_S + w_T,
$$

with strict inequality if and only if $B_S > 0$ and $B_T > 0$.

The source states the inequality as strict without a condition; it is an equality when $B_S = 0$ or $B_T = 0$, so strictness is stated here only for $B_S, B_T > 0$.

**Proof.** Put $r = 1/(\eta - 1) > 0$. For any set $X$ of types, $B_X \ge 0$ and $1 - w_X = (1 + B_X)^{-r}$. By the theorem, $B_{S \cup T} = B_S + B_T$. Write $a = B_S$, $b = B_T$, $u = (1 + a)^{-r}$ and $v = (1 + b)^{-r}$, so $u, v \in (0, 1]$. The claim $w_{S \cup T} \le w_S + w_T$ reads

$$
1 - (1 + a + b)^{-r} \le (1 - u) + (1 - v), \qquad \text{that is,} \qquad u + v \le 1 + (1 + a + b)^{-r}.
$$

Since $a, b \ge 0$, we have $1 + a + b \le (1 + a)(1 + b)$, and $x \mapsto x^{-r}$ is decreasing on $(0, \infty)$, so $(1 + a + b)^{-r} \ge (1 + a)^{-r}(1 + b)^{-r} = uv$. Also $1 + uv - u - v = (1 - u)(1 - v) \ge 0$. Together,

$$
u + v \le 1 + uv \le 1 + (1 + a + b)^{-r}.
$$

If $a > 0$ and $b > 0$, then $u < 1$ and $v < 1$, so $(1 - u)(1 - v) > 0$ and the first inequality is strict. If $a = 0$, then $u = 1$ and both sides equal $1 + v$, so $w_{S \cup T} = w_T = w_S + w_T$. The case $b = 0$ is symmetric. So equality holds exactly when $B_S = 0$ or $B_T = 0$.

## Depends on

- [Multiple-catastrophe consumption model and willingness to pay](multiple-catastrophe-model-and-willingness-to-pay.md)

## Proof depends on

None.

## Sources

- I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of Scylla and Charybdis", *American Economic Review* 105(10):2947–2985, 2015, <https://doi.org/10.1257/aer.20140806>; author's final accepted version (LSE Research Online), Result 1, equation (12), its proof, and the subadditivity consequence stated after it (Section III).
