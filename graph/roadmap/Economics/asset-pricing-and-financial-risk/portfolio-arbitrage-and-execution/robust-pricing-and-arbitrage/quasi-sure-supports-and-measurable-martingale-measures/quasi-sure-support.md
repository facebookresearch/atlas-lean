# Quasi-sure support of a family of laws

Let $\mathcal R$ be a nonempty family of [probability measures](../../../../../Probability/foundations/probability-measures/is-probability-measure.md) on the [Borel σ-field](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md) of $\mathbb R^d$, and let

$$\operatorname{supp}(\mathcal R) := \bigcap \{A \subseteq \mathbb R^d \text{ closed} : R(A) = 1 \text{ for all } R \in \mathcal R\}.$$

Then $\operatorname{supp}(\mathcal R)$ is the smallest closed set $A \subseteq \mathbb R^d$ with $R(A) = 1$ for all $R \in \mathcal R$. In particular, if $\mathcal P$ is a nonempty set of probability measures on a measurable space $(\Omega, \mathcal F)$ and $X : \Omega \to \mathbb R^d$ is measurable, then

$$\operatorname{supp}_{\mathcal P}(X) := \operatorname{supp}\{P \circ X^{-1} : P \in \mathcal P\}$$

is the smallest closed set $A \subseteq \mathbb R^d$ with $P\{X \in A\} = 1$ for all $P \in \mathcal P$.

## Depends on

- [Probability measures](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [Separable spaces](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 4.1, Lemma 4.2 and its proof (PDF pp. 18–19).
