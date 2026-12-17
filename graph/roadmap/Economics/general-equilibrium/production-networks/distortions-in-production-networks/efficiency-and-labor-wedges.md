# Efficiency and labor wedges

In a [production network with distortions](production-network-with-distortions.md), let $C(s)$ and $L(s)$ be equilibrium consumption and labor in state $s$. The *efficiency wedge* (aggregate TFP) $A(s)$ and the *labor wedge* $\Lambda(s)$ are defined by

$$C(s) = A(s)\,L(s), \qquad \frac{V'(L(s))}{U'(C(s))} = \Lambda(s)\,A(s).$$

The *efficient steady state* is the state with $a = \mathbf 1$ and $\varphi = \mathbf 1$, and the *Domar weight* of sector $i$ there is $\lambda_i = p_iy_i/C$.

**Theorem.** Near the efficient steady state, assuming $A$ and $\Lambda$ are differentiable in $(\log a, \log\varphi)$:

1. *(Hulten.)* $\partial\log A/\partial\log a_i = \lambda_i$ for every sector $i$;
2. sectoral distortions have no first-order effect on TFP and a first-order effect on the labor wedge equal to their Domar weights: $\partial\log A/\partial\log\varphi_i = 0$ and $\partial\log\Lambda/\partial\log\varphi_i = \lambda_i$.

## Depends on

- [Production network with distortions](production-network-with-distortions.md)

## Proof depends on

- [Equilibrium allocations with distortions](equilibrium-allocations-with-distortions.md)
- [Hulten's theorem](../beyond-hulten-s-theorem/hulten-s-theorem.md)

## Proof sketch

A proof must:

- show that with constant returns, efficient aggregate consumption from labor $L$ is $L$ times its value at $L = 1$. Then part 1 is [Hulten's theorem](../beyond-hulten-s-theorem/hulten-s-theorem.md) applied to the economy with labor fixed at one, with effective productivities $a$ and Domar weights as sales over consumption;
- for part 2, use that at $\varphi = \mathbf 1$ the allocation maximizes $C/L$ given $a$, so the envelope theorem kills the first-order effect of $\varphi$ on $A$;
- differentiate the labor condition of [equilibrium allocations with distortions](equilibrium-allocations-with-distortions.md) along the equilibrium, aggregating the sectoral wedges through the input-output structure to obtain $\lambda_i$.

The source notes that the efficient point need not be a steady state.

## Sources

- S. Bigio and J. La'O, "Distortions in production networks", *The Quarterly Journal of Economics* 135(4):2187–2253, 2020, <https://doi.org/10.1093/qje/qjaa018>: Section 4, Definitions 2–3 and Theorems 1–2, with proofs in the appendix. Locators are to the working paper of April 22, 2020, whose text was read, with page numbers as printed; the published numbering was not checked. Pages 12–14 and 47–51.
