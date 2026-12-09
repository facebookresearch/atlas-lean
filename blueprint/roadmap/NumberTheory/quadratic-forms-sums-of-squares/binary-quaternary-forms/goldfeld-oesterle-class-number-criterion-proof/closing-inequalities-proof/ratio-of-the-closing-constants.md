# The ratio of the closing constants

Let $M$, $\gamma$, $\Psi$ and $G$ satisfy the conditions (C1)–(C4), and let $\alpha_5$ be as in [the upper bound for $J(U^*)$](upper-bound-for-j-u-star.md)
and $\alpha_6$ as in [the lower bound for $J(U)$](lower-bound-for-j.md).

**Lemma.** There are a real number $\lambda_0$ and, for $\lambda \ge \lambda_0$, a number $c_7(\lambda)$, depending on $\lambda$, $\Psi$ and
$M$ but not on $G$, $K$, $h$ or $d$, with $c_7(\lambda) \to 0$ as $\lambda \to +\infty$, such that $V \ge e^2$, $\alpha_6 > 0$ and
$\alpha_5/\alpha_6 \le 1 + c_7(\lambda)$, and moreover $\alpha_5 \prod_{p \in P(d),\, p \ge U} (1 + 1/p) \le (1 + c_7(\lambda))\, \alpha_6$, whenever
$\lambda \ge \lambda_0$ and $d \ge e^{\lambda h}$; here $\alpha_6$ may be formed with any set $P \subseteq P(d)$ in place of $P_U(d)$.

Oesterlé states $\alpha_6 > 0$ and $\alpha_5/\alpha_6 \le 1 + c_7(\lambda)$ for $\lambda \ge \lambda_0$ and $d \ge e^{\lambda h}$ (p. 319). The condition $V \ge e^2$, the clause beginning "moreover" and the freedom to form $\alpha_6$ with any $P \subseteq P(d)$ are not in Oesterlé; they are added here for the products over $P_U(d)$, the primes of $P(d)$ below $U$.

## Proof

By genus theory, $P(d)$ has at most $\log_2 h$ elements, and for distinct primes $p$ the factors $(1 - p^{-1/4})^{-2}$ are at
most $\sqrt 2$ beyond a fixed bound, so $\prod_{p \in P} (1 - p^{-1/4})^{-2} \le C\sqrt h$ for an absolute constant $C$ and every
$P \subseteq P(d)$; as $\log d \ge \lambda h$, this term divided by $\log d$ tends to $0$. The other terms of $\alpha_5 - 1$ and $1 - \alpha_6$
are bounded by the quantities of [the uniform estimates](uniform-estimates-for-the-closing-constants.md), and $|\operatorname{Re}(G_p'(1)/G_p(1))| \le 4p^{-1/2} \log p/(1 - p^{-1})$ for $p \in P_U(d)$ by (C2).

## Depends on

- [The upper bound for $J(U^*)$](upper-bound-for-j-u-star.md), for $\alpha_5$
- [The lower bound for $J(U)$](lower-bound-for-j.md), for $\alpha_6$

## Proof depends on

- [Uniform estimates for the closing constants](uniform-estimates-for-the-closing-constants.md)
- [Genus theory bound on the prime divisors of a fundamental discriminant](../../genus-two-power-dvd-class-number.md)
- [A product bound for the closing constants](../exists-closing-primes-bounds.md), for $\prod_{p \in P} (1 - p^{-1/4})^{-2} \le C\sqrt h$ for every $P \subseteq P(d)$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84,
  exposé 631, Astérisque 121–122 (1985), 309–323, §3.5 (pp. 318–319),
  [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/): $\lambda_0$ and $c_7(\lambda)$ (p. 319).
