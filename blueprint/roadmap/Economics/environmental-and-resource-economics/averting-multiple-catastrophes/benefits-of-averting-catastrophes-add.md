# Utility-based benefits of averting catastrophes add up

In the [multiple-catastrophe model](multiple-catastrophe-model-and-willingness-to-pay.md), with $\eta > 1$ and $\delta - \kappa(1-\eta) > 0$:

**Theorem.** For every set $S$ of catastrophe types,

$$
(1 - w_S)^{1-\eta} - 1 = \sum_{i \in S} \left[ (1 - w_i)^{1-\eta} - 1 \right],
$$

that is, the utility-based benefit of eliminating $S$ is $\sum_{i \in S} B_i$.

**Proof.** Since each type contributes its own additive term to the cumulant-generating function, $\sum_{i \in S} \kappa^{(i)}(\theta) = (|S| - 1)\kappa(\theta) + \kappa^{(S)}(\theta)$. Evaluating at $\theta = 1 - \eta$, subtracting from $|S|\delta$ and dividing by $\delta - \kappa(1-\eta)$ gives $\sum_{i \in S}(1 - w_i)^{1-\eta} = (|S| - 1) + (1 - w_S)^{1-\eta}$ by the defining equation of willingness to pay.

Consequently willingness to pay is subadditive: if the types are split into two groups, the willingness to pay to eliminate all of them is smaller than the sum of the two groups' willingness to pay.

## Depends on

- [Multiple-catastrophe consumption model and willingness to pay](multiple-catastrophe-model-and-willingness-to-pay.md)

## Proof depends on

None.

## Sources

- I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of Scylla and Charybdis", *American Economic Review* 105(10):2947–2985, 2015, <https://doi.org/10.1257/aer.20140806>; author's final accepted version (LSE Research Online), Result 1, equation (12), its proof, and the subadditivity consequence stated after it (Section III).
