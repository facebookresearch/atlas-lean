# Growth with a general number of products

Consider a [dynamic economy with endogenous production networks](dynamic-economy-with-endogenous-production-networks.md) whose Assumptions 1′, 2′, 3 and 5 hold, modified so that the number of products existing at time $t$ is $n(t)$ rather than $t$. Each industry chooses its suppliers among the $n(t)$ existing products. Suppose the log productivities satisfy this version of Assumption 4: there is $D > 0$ with

$$\lim_{t \to \infty} \frac{1}{t} \max_{S \subseteq \{1, \dots, n(t)\}} a_i(S, t) = D \quad \text{almost surely, for every } i.$$

Let $\mathcal L$ be the Leontief inverse of the full matrix of exponents.

**Theorem.** Almost surely,

$$g^* = D \sum_{i, j \ge 1} \beta_i\, \mathcal L_{ij} > 0.$$

## Depends on

- [Dynamic economy with endogenous production networks](dynamic-economy-with-endogenous-production-networks.md)
- [Sustained growth with endogenous production networks](sustained-growth-with-endogenous-production-networks.md)

## Proof depends on

None.

## Proof sketch

A proof must:

- state the conditions on $n(t)$ that it uses, at least that $n(t)$ is nondecreasing and tends to infinity, and redefine real GDP and the price index over the $n(t)$ products;
- adapt the lower and upper bounds of [sustained growth with endogenous production networks](sustained-growth-with-endogenous-production-networks.md), and [asymptotic growth rate and the price index](asymptotic-growth-rate-and-the-price-index.md), whose bound on nominal GDP depends on the number of products.

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 5.3, Corollary 2 and its footnote 27, p. 57.
