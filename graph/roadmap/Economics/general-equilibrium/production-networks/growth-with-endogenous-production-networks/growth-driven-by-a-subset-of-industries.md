# Growth driven by a subset of industries

Consider a [dynamic economy with endogenous production networks](dynamic-economy-with-endogenous-production-networks.md) whose Assumptions 1′, 2′, 3 and 5 hold, with log productivities as in Assumption 4 of [sustained growth with endogenous production networks](sustained-growth-with-endogenous-production-networks.md), with constant $D > 0$. Suppose there is a finite nonempty set $\mathcal S$ of industries such that:

- each $i \in \mathcal S$ chooses its suppliers $S^*_i(t) \subseteq \{1, \dots, t\}$;
- every other industry cannot choose its suppliers.

Let $\mathcal L$ be the Leontief inverse of the full matrix of exponents.

**Theorem.** Almost surely,

$$g^* = D \sum_{i \ge 1} \sum_{j \in \mathcal S} \beta_i\, \mathcal L_{ij} > 0.$$

## Depends on

- [Dynamic economy with endogenous production networks](dynamic-economy-with-endogenous-production-networks.md)
- [Sustained growth with endogenous production networks](sustained-growth-with-endogenous-production-networks.md)

## Proof depends on

None.

## Proof sketch

A proof must:

- specify the technologies of the industries that cannot choose: their supplier sets and productivities over time, and which of Assumptions 4 and 5 they satisfy;
- show that their prices grow more slowly than those of $\mathcal S$, so that only the block $j \in \mathcal S$ of the Leontief inverse contributes;
- adapt the lower and upper bounds of [sustained growth with endogenous production networks](sustained-growth-with-endogenous-production-networks.md).

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 5.3, Corollary 1 and the paragraph before it, pp. 56–57.
