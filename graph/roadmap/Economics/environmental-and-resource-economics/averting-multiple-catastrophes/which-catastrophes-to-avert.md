# Which catastrophes to avert: benefits add, costs multiply

In the [multiple-catastrophe model](multiple-catastrophe-model-and-willingness-to-pay.md), with $\eta > 1$ and $\delta - \kappa(1-\eta) > 0$, society chooses a set $S \subseteq \{1, \dots, N\}$ of catastrophe types to eliminate, paying the permanent taxes $\tau_i$, $i \in S$, to maximize welfare net of taxes.

**Theorem.** A set $S$ maximizes welfare net of taxes if and only if it solves

$$
\max_{S \subseteq \{1, \dots, N\}} \; V(S) = \frac{1 + \sum_{i \in S} B_i}{\prod_{i \in S} (1 + K_i)},
$$

with $V(\varnothing) = 1$.

**Proof.** Eliminating $S$ gives welfare

$$
\prod_{i \in S}(1-\tau_i)^{1-\eta} / \big((1-\eta)(\delta - \kappa^{(S)}(1-\eta))\big).
$$

By the defining equation of $w_S$ and [the additivity of benefits](benefits-of-averting-catastrophes-add.md) this equals

$$
\prod_{i \in S}(1 + K_i) / \big((1-\eta)(\delta - \kappa(1-\eta))(1 + \sum_{i \in S} B_i)\big).
$$

Since $(1-\eta)(\delta - \kappa(1-\eta)) < 0$, maximizing it is maximizing $V(S)$.

The problem is not separable: averting one catastrophe raises the hurdle for the others.

**Corollary (the hurdle for a second catastrophe).** Let $i \ne j$. Then $V(\{i, j\}) > V(\{i\})$ if and only if $B_j > K_j(1 + B_i)$, and $V(\{i, j\}) = V(\{i\})$ if and only if $B_j = K_j(1 + B_i)$. When $K_j > 0$, the condition reads $B_j/K_j > 1 + B_i$.

**Proof.** Since $1 + K_i > 0$,

$$
V(\{i, j\}) - V(\{i\}) = \frac{(1 + B_i + B_j) - (1 + B_i)(1 + K_j)}{(1 + K_i)(1 + K_j)} = \frac{B_j - K_j(1 + B_i)}{(1 + K_i)(1 + K_j)},
$$

and the denominator is positive.

So with two types, if type $i$ is averted, type $j$ is worth adding exactly when its benefit–cost ratio clears the hurdle $1 + B_i$, which exceeds $1$ whenever $B_i > 0$.

**Corollary (many identical catastrophes).** Suppose all $N$ types have the same $B_i = B > 0$ and $K_i = K > 0$. Then $V(S) = v(|S|)$ with $v(m) = (1 + mB)/(1 + K)^m$.

The source treats $m$ as a continuous variable and obtains $m^\ast = 1/\log(1 + K) - 1/B$ from the first-order condition.

## Depends on

- [Multiple-catastrophe consumption model and willingness to pay](multiple-catastrophe-model-and-willingness-to-pay.md)

## Proof depends on

- [Utility-based benefits of averting catastrophes add up](benefits-of-averting-catastrophes-add.md)

## Sources

- I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of Scylla and Charybdis", *American Economic Review* 105(10):2947–2985, 2015, <https://doi.org/10.1257/aer.20140806>; author's final accepted version (LSE Research Online), Section III: welfare net of taxes (14), Result 2 with problem (16) and its proof, Example 1 (many identical catastrophes, eqs (17)–(18) and the continuous optimum $m^\ast = 1/\log(1+K) - 1/B$, integrality ignored by the source) and the two-catastrophe hurdle (19) (accepted manuscript, PDF pages 14–17, printed pages 12–15).
