# Kersting-Schweinsberg-Wakolbinger fluctuations of functionals of the evolving Beta-coalescent

For the evolving genealogy of a population whose genealogy is the $\mathrm{Beta}(2-\alpha,\alpha)$-coalescent, the fluctuations of the total tree length over time converge to a stationary stable moving-average process.

Let $1 \lt \alpha \lt (1+\sqrt5)/2$ and consider an infinitely large population evolving according to a $\Lambda$-Fleming-Viot dynamics with $\Lambda = \mathrm{Beta}(2-\alpha,\alpha)$, whose genealogy at any time is the corresponding $\Lambda$-coalescent, constructed by lookdown. Let $L_n(t)$ be the total branch length of the genealogy of $n$ individuals at time $t$, and let $c_1 n^{2-\alpha}$ be its first-order growth.

**Theorem (Kersting, Schweinsberg and Wakolbinger, 2014).** There is a normalisation $b_n \to \infty$ of order $n^{1/\alpha - \alpha + 1}$ such that, with time rescaled by $n^{\alpha - 1}$, the process

$$
\Bigl(\frac{L_n(n^{1-\alpha}t) - c_1n^{2-\alpha}}{b_n}\Bigr)_{t \in \mathbb R}
$$

converges in finite-dimensional distributions to a stationary stable moving-average process driven by the Poisson point process of large reproduction events; analogous results hold for the number of external branches. Hence tree-length fluctuations in the evolving genealogy are driven by rare large reproduction events.

## Depends on

- [The Beta-coalescent measure on the unit interval](../../../coalescent-theory/multiple-merger-coalescents/merger-rates-and-beta-coalescents/beta-lambda.md)
- [Infinite lookdown, de Finetti limit and the Λ-Fleming–Viot process](../../../coalescent-theory/coalescents/infinite-lookdown-de-finetti-limit-and-lambda-fl.md)

## Proof depends on

- [Speed of coming down from infinity of the Beta-coalescent](../../../coalescent-theory/multiple-merger-coalescents/speed-of-coming-down-from-infinity/speed-of-coming-down-from-infinity-of-the-beta-c.md)
- [Poisson construction of the Λ-coalescent](../../../coalescent-theory/coalescents/poisson-construction-of-lambda-coalescents.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The evolving Beta-coalescent and its lookdown description.
2. Representation of total length as a functional of the Poisson point process of reproduction events and its stable fluctuations.
3. Convergence to a stationary stable moving-average process and the corresponding results for external branches.

## Sources

- [Kersting, Schweinsberg and Wakolbinger, *The evolving beta coalescent*, Electronic Journal of Probability (2014)](https://doi.org/10.1214/EJP.v19-3332)
