# Open hit sets of a quasi-sure support are analytic

**Lemma (Bouchard and Nutz, proof of Lemma 4.3, p. 840).** Let $\Omega$ and $E$ be Polish spaces, let $d$ be a positive integer, and give the space $\mathcal P(E)$ of Borel probability measures on $E$ the weak topology. Let $\mathfrak P$ assign a nonempty family of measures in $\mathcal P(E)$ to every $\omega \in \Omega$, with analytic graph in $\Omega \times \mathcal P(E)$. Let $X : \Omega \times E \to \mathbb R^d$ be Borel and let $\Lambda(\omega)$ be the smallest closed subset of $\mathbb R^d$ that carries the law of $X(\omega,\cdot)$ under every $P \in \mathfrak P(\omega)$. For every open $O \subseteq \mathbb R^d$, the set $\{\omega \in \Omega : \Lambda(\omega) \cap O \ne \varnothing\}$ is analytic.

**Proof.** Let $\Phi(\omega,P)$ be the law of $X(\omega,\cdot)$ under $P$. The pairs $(\omega,R)$ with $R=\Phi(\omega,P)$ for some $P \in \mathfrak P(\omega)$ form an analytic set: they are the image of the graph of $\mathfrak P$ under the Borel map $(\omega,P) \mapsto (\omega,\Phi(\omega,P))$. The support meets $O$ exactly when one of these laws $R$ gives $O$ positive mass. Since $R \mapsto R(O)$ is Borel, restricting the analytic set to $R(O)>0$ and projecting onto $\Omega$ gives the claimed analytic set.

## Depends on

- [Quasi-sure support of a family of laws](quasi-sure-support.md)
- [Analytic sets](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/analytic-set.md)
- [Probability measures on a Polish space form a Polish space](../../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md)

## Proof depends on

- [Borel measurability of the map of parameterized laws](borel-map-of-parameterized-laws.md)
- [Borel images and preimages of analytic sets](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/borel-images-and-preimages-of-analytic-sets.md)

## Sources

- B. Bouchard and M. Nutz, “Arbitrage and duality in nondominated discrete-time models”, *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 4.1, proof of Lemma 4.3, projection formula for the open hit set (p. 840).
