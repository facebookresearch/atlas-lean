# Measurability of the quasi-sure support and of its polar cone

Let $\Omega$ and $\Omega_1$ be Polish spaces, give $\mathcal P(\Omega_1)$ the weak topology (a [Polish space](../../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md)), and let $\mathcal P : \Omega \to 2^{\mathcal P(\Omega_1)}$ have nonempty values and an [analytic](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/analytic-set.md) graph

$$\{(\omega, P) : P \in \mathcal P(\omega)\} \subseteq \Omega \times \mathcal P(\Omega_1).$$

Let $X : \Omega \times \Omega_1 \to \mathbb R^d$ be Borel, and let

$$\Lambda(\omega) := \operatorname{supp}_{\mathcal P(\omega)}(X(\omega, \cdot)) \subseteq \mathbb R^d, \qquad \Lambda^\circ(\omega) := \{y \in \mathbb R^d : y \cdot v \ge 0 \text{ for all } v \in \Lambda(\omega)\},$$

with the [quasi-sure support](quasi-sure-support.md). A set-valued map $\Psi$ from $\Omega$ to subsets of $\mathbb R^d$ is called universally measurable if $\{\omega : \Psi(\omega) \cap A \ne \emptyset\}$ is [universally measurable](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/universal-sigma-algebra.md) for every closed $A \subseteq \mathbb R^d$. Then $\Lambda$ is closed-valued and universally measurable, $\Lambda^\circ$ is nonempty-closed-valued and universally measurable, and for every $\omega \in \Omega$,

$$\Lambda^\circ(\omega) = \{y \in \mathbb R^d : y \cdot X(\omega, \cdot) \ge 0\ \mathcal P(\omega)\text{-quasi surely}\}.$$

## Depends on

- [Quasi-sure support of a family of laws](quasi-sure-support.md)
- [Analytic sets](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/analytic-set.md)
- [Universal σ-algebra and universally measurable maps](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/universal-sigma-algebra.md)
- [Probability measures on a Polish space form a Polish space](../../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md)

## Proof depends on

- [Borel images and preimages of analytic sets](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/borel-images-and-preimages-of-analytic-sets.md)
- [Analytic sets are universally measurable](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/analytic-sets-are-universally-measurable.md)
- [Quasi-sure support of a family of laws](quasi-sure-support.md)

## Expansion

A proof needs two facts from Rockafellar, "Integral functionals, normal integrands and measurable selections" (1976): for set-valued maps into $\mathbb R^d$, measurability against open sets is equivalent to measurability against closed sets (Proposition 1A), and the polar cone of a measurable closed-valued map is measurable. Each needs its own page, linked here. Until these are in place, this page is not ready.

- Prove that the map $\ell \colon \Omega \times \mathcal P(\Omega_1) \to \mathcal P(\mathbb R^d)$, $\ell(\omega, P) = P \circ X(\omega, \cdot)^{-1}$, is Borel (stated without proof in Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.3, p. 19).
- Prove that the set-valued map $R(\omega) = \{P \circ X(\omega, \cdot)^{-1} : P \in \mathcal P(\omega)\}$ has analytic graph (used without proof in Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.3, p. 19, citing D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, 1978, Proposition 7.40, p. 165).
- Prove that for every open $O \subseteq \mathbb R^d$ the set $\{\omega : \Lambda(\omega) \cap O \ne \emptyset\}$ equals the projection to $\Omega$ of $\{(\omega, R) \in \operatorname{graph}(R) : R(O) > 0\}$ (Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.3, p. 19).
- Prove that this set is analytic and universally measurable (Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.3, p. 19).
- Prove that a set-valued map from a measurable space to $\mathbb R^d$ is measurable against open sets if and only if it is measurable against closed sets (used without proof in Bouchard and Nutz, 2015, arXiv:1305.6008v3, Remark 4.1, p. 18, citing R. T. Rockafellar, 1976, Proposition 1A).
- Prove that the polar cone of a universally measurable closed-valued map into $\mathbb R^d$ is universally measurable (used without proof in Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.3, pp. 19–20, citing R. T. Rockafellar, 1976, Proposition 1H and Corollary 2T).
- Prove that if $y \cdot v < 0$ for some $v \in \Lambda(\omega)$, then some $P \in \mathcal P(\omega)$ has $P\{y \cdot X(\omega, \cdot) < 0\} > 0$ (Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.3, p. 20).

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 4.1, Remark 4.1 and Lemma 4.3 with its proof (PDF pp. 18–20).
- arXiv:1305.6008v3 (2015), read; published as B. Bouchard and M. Nutz, *The Annals of Applied Probability* 25(2):823–859, 2015. The step locators follow this version.
