# Projection and measurable selection for Suslin sets over the universal σ-algebra

A *paving* on a set $Z$ is a collection $\mathcal A$ of subsets of $Z$. A *Suslin scheme* on $\mathcal A$ is a map $s \mapsto A_s$ from finite sequences $s$ of positive integers to $\mathcal A$; its *nucleus* is

$$\bigcup_{\sigma \in \mathbb N^{\mathbb N}} \bigcap_{n \ge 1} A_{(\sigma_1, \dots, \sigma_n)},$$

and $\mathbf A[\mathcal A]$ denotes the set of all nuclei of Suslin schemes on $\mathcal A$.

Let $X$ and $Y$ be Polish spaces, let $\mathcal U(X)$ be the [universal σ-algebra](universal-sigma-algebra.md) of $X$, and let $\mathcal B(Y)$ be the [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md) of $Y$. If $\Gamma \in \mathbf A[\mathcal U(X) \otimes \mathcal B(Y)]$, then $\mathrm{proj}_X(\Gamma) \in \mathcal U(X)$, and there is a $\mathcal U(X)$-measurable map $\gamma : \mathrm{proj}_X(\Gamma) \to Y$ whose graph is contained in $\Gamma$.

## Depends on

- [Universal σ-algebra and universally measurable maps](universal-sigma-algebra.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

The source states this as a special case of Leese, "Measurable selections and the uniformization of Souslin sets" (*American Journal of Mathematics* 100, 1978), Theorem 5.5, by the argument in the proof of that theorem's corollary and the scholium after it, together with $\mathbf A[\mathcal U(X)] = \mathcal U(X)$ because $\mathcal U(X)$ is universally complete (Bertsekas and Shreve 1978, Proposition 7.42). It gives no further proof.

## Expansion

A proof needs Leese (1978), Theorem 5.5, its corollary and scholium, and the universal completeness of the universal σ-algebra (Bertsekas and Shreve 1978, Proposition 7.42), each on its own page linked here. Until these are in place, this page is not ready.

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 4.3, the Suslin operation before Lemma 4.11 and Lemma 4.11 (PDF pp. 26–27), stated there for $X = \Omega_t$ and a Polish $Y = \Omega'$.
