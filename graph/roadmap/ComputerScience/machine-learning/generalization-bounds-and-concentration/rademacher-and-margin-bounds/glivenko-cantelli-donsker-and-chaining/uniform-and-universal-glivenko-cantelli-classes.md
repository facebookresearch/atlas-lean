# Dudley-Gine-Zinn empirical-entropy criterion and universal versus uniform Glivenko-Cantelli classes

A bounded class is uniformly Glivenko-Cantelli over all laws iff its normalized empirical $L_1$ entropy vanishes uniformly; for classes of sets this means finite VC dimension, while universal Glivenko-Cantelli classes form a strictly larger family.

Let $F$ be a nonempty uniformly bounded, image-admissible Suslin class of measurable functions on $(Z, \mathcal{A})$, and for a law $P$ let $P_n$ be the empirical measure of $n$ i.i.d. draws. $F$ is universal Glivenko-Cantelli if it is Glivenko-Cantelli for every law $P$, and uniform Glivenko-Cantelli if for every $\varepsilon > 0$,

$$
\lim_{n \to \infty}\sup_{P}\Pr\Big( \sup_{m \ge n}\sup_{f \in F}|P_m f - Pf| > \varepsilon \Big) = 0 .
$$

**Theorem (Dudley-Gine-Zinn).** (i) $F$ is uniform Glivenko-Cantelli if and only if, for every $\varepsilon > 0$,

$$
\lim_{n \to \infty}\sup_{P}\frac{1}{n}\mathbb{E}\log N\big(\varepsilon, F, L_1(P_n)\big) = 0 .
$$

(ii) A class of sets is uniform Glivenko-Cantelli if and only if it has finite VC dimension. (iii) There are universal Glivenko-Cantelli classes of sets that are not uniform Glivenko-Cantelli.

## Expansion

Part (i) combines symmetrization, Hoeffding bounds uniform in $P$ over empirical covers, and a converse showing that if the normalized entropy stays positive at some scale, one can choose laws (empirical measures) under which the deviation remains large. Part (ii) is the indicator case, where uniform entropy growth is governed by the Sauer-Shelah lemma. Part (iii) exhibits an infinite-VC class that is Glivenko-Cantelli for every law. The equivalent scale-sensitive form of (i), finiteness of the fat-shattering dimension at every scale, is the Alon-Ben-David-Cesa-Bianchi-Haussler theorem and is not restated here. A good expansion adds pages for image-admissible Suslin measurability and the uniform-in-$P$ symmetrization lemma.

## Depends on

- [Vapnik-Chervonenkis necessary and sufficient entropy condition for uniform convergence](vapnik-chervonenkis-entropy-condition.md)
- [VC classes have uniform convergence (upper half of the quantitative fundamental theorem)](../../vc-and-natarajan-classes/vc-classes-have-uniform-convergence.md)

## Proof depends on

- [Vapnik-Chervonenkis necessary and sufficient entropy condition for uniform convergence](vapnik-chervonenkis-entropy-condition.md)
- [Sauer bound for the growth function](../../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/growth-function-and-sauer-closed-form/growth-function-le-sum.md)
- [Double-sample symmetrization: ghost samples and coordinate swaps](../../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/double-sample-symmetrization.md)

## Sources

- R. M. Dudley, E. Gine, J. Zinn, *Uniform and universal Glivenko-Cantelli classes*, Journal of Theoretical Probability 4(3) (1991), main theorems on uniform versus universal Glivenko-Cantelli classes (empirical entropy criterion, VC characterization and separating example). <https://doi.org/10.1007/bf01210321>
