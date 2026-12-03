# Joint measurability of lower semicontinuous integrands

Let $(A, \mathcal A)$ be a measurable space and let $\theta : \mathbb R^d \times A \to [-\infty, \infty]$ be such that $\omega \mapsto \theta(y, \omega)$ is $\mathcal A$-measurable for every $y \in \mathbb R^d$ and $y \mapsto \theta(y, \omega)$ is lower semicontinuous for every $\omega \in A$. Then $\theta$ is $\mathcal B(\mathbb R^d) \otimes \mathcal A$-measurable, where $\mathcal B(\mathbb R^d)$ is the [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md) of $\mathbb R^d$.

## Depends on

- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

The proof writes

$$\{\theta \ge c\} = \bigcap_{n \ge 1} \bigcup_{k \ge 1} B_{1/n}(y_k) \times \{\theta(y_k, \cdot) > c - 1/n\}$$

for a dense sequence $(y_k)$ in $\mathbb R^d$; it uses no other result.

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 4.3, Lemma 4.12 and its proof (PDF p. 28).
