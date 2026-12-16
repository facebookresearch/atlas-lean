# Measurability of the quasi-sure support and of its polar cone

Let $\Omega$ and $\Omega_1$ be Polish spaces, give $\mathcal P(\Omega_1)$ the weak topology (a [Polish space](../../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md)), and let $\mathcal P : \Omega \to 2^{\mathcal P(\Omega_1)}$ have nonempty values and an [analytic](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/analytic-set.md) graph

$$\{(\omega, P) : P \in \mathcal P(\omega)\} \subseteq \Omega \times \mathcal P(\Omega_1).$$

Let $X : \Omega \times \Omega_1 \to \mathbb R^d$ be Borel, and let

$$\Lambda(\omega) := \operatorname{supp}_{\mathcal P(\omega)}(X(\omega, \cdot)) \subseteq \mathbb R^d, \qquad \Lambda^\circ(\omega) := \{y \in \mathbb R^d : y \cdot v \ge 0 \text{ for all } v \in \Lambda(\omega)\},$$

with the [quasi-sure support](quasi-sure-support.md). A set-valued map $\Psi$ from $\Omega$ to subsets of $\mathbb R^d$ is called universally measurable if $\{\omega : \Psi(\omega) \cap A \ne \emptyset\}$ is [universally measurable](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/universal-sigma-algebra.md) for every closed $A \subseteq \mathbb R^d$. Then $\Lambda$ is closed-valued and universally measurable, $\Lambda^\circ$ is nonempty-closed-valued and universally measurable, and for every $\omega \in \Omega$,

$$\Lambda^\circ(\omega) = \{y \in \mathbb R^d : y \cdot X(\omega, \cdot) \ge 0\ \mathcal P(\omega)\text{-quasi surely}\}.$$

For the last identity, suppose that $y \cdot v < 0$ for some $v \in \Lambda(\omega)$. The open half-space $\{z \in \mathbb R^d : y \cdot z < 0\}$ contains $v$, so $X(\omega, \cdot)$ falls into it with positive probability under some $P \in \mathcal P(\omega)$: otherwise $\Lambda(\omega)$ without this half-space would be a smaller closed set of full measure. Thus $P\{y \cdot X(\omega, \cdot) < 0\} > 0$. Conversely, $X(\omega, \cdot) \in \Lambda(\omega)$ almost surely under every $P \in \mathcal P(\omega)$.

## Depends on

- [Quasi-sure support of a family of laws](quasi-sure-support.md)
- [Analytic sets](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/analytic-set.md)
- [Universal σ-algebra and universally measurable maps](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/universal-sigma-algebra.md)
- [Probability measures on a Polish space form a Polish space](../../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md)

## Proof depends on

- [Borel images and preimages of analytic sets](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/borel-images-and-preimages-of-analytic-sets.md)
- [Analytic sets are universally measurable](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/analytic-sets-are-universally-measurable.md)
- [Quasi-sure support of a family of laws](quasi-sure-support.md)
- [Open hit sets of a quasi-sure support are analytic](analytic-open-hits-of-quasi-sure-support.md)
- [Open and closed hit tests for closed-valued Euclidean maps](open-and-closed-hit-tests.md)
- [Universal measurability of the positive polar cone](universal-measurability-of-the-positive-polar-cone.md)

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 4.1, Remark 4.1 and Lemma 4.3 with its proof (PDF pp. 18–20 of [arXiv:1305.6008v3](https://arxiv.org/abs/1305.6008v3)).
