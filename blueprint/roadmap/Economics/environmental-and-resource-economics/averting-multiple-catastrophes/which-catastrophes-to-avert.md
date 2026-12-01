# Which catastrophes to avert: benefits add, costs multiply

In the [multiple-catastrophe model](multiple-catastrophe-model-and-willingness-to-pay.md), with $\eta > 1$ and $\delta - \kappa(1-\eta) > 0$, society chooses a set $S \subseteq \{1, \dots, N\}$ of catastrophe types to eliminate, paying the permanent taxes $\tau_i$, $i \in S$, to maximize welfare net of taxes.

**Theorem.** A set $S$ maximizes welfare net of taxes if and only if it solves

$$
\max_{S \subseteq \{1, \dots, N\}} \; V(S) = \frac{1 + \sum_{i \in S} B_i}{\prod_{i \in S} (1 + K_i)},
$$

with $V(\varnothing) = 1$.

**Proof.** Eliminating $S$ gives welfare $\prod_{i \in S}(1-\tau_i)^{1-\eta} / \big((1-\eta)(\delta - \kappa^{(S)}(1-\eta))\big)$. By the defining equation of $w_S$ and [the additivity of benefits](benefits-of-averting-catastrophes-add.md) this equals $\prod_{i \in S}(1 + K_i) / \big((1-\eta)(\delta - \kappa(1-\eta))(1 + \sum_{i \in S} B_i)\big)$. Since $(1-\eta)(\delta - \kappa(1-\eta)) < 0$, maximizing it is maximizing $V(S)$.

The problem is not separable: averting one catastrophe raises the hurdle for the others. With two types and type 1 averted, type 2 should also be averted exactly when $B_2/K_2 > 1 + B_1$. Averting a large number of individually worthwhile small catastrophes is generally not optimal.

## Depends on

- [Multiple-catastrophe consumption model and willingness to pay](multiple-catastrophe-model-and-willingness-to-pay.md)

## Proof depends on

- [Utility-based benefits of averting catastrophes add up](benefits-of-averting-catastrophes-add.md)

## Sources

- I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of Scylla and Charybdis", *American Economic Review* 105(10):2947–2985, 2015, <https://doi.org/10.1257/aer.20140806>; author's final accepted version (LSE Research Online), Section III: welfare net of taxes (14), Result 2 with problem (16) and its proof, Example 1 and the two-catastrophe hurdle (19).
