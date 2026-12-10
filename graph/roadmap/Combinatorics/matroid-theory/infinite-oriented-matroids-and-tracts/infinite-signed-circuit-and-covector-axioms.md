# Infinite oriented matroids via orthogonal dual pairs

An infinite oriented matroid in orthogonal dual-pair form equips an underlying Bruhn–Diestel–Kriesell–Pendavingh–Wollan infinite matroid $\underline{M}$ and its dual $(\underline{M})^*$ on an arbitrary ground set $E$ with symmetric, incomparable signed circuit and cocircuit families satisfying signed orthogonality.

Let $E$ be an arbitrary (possibly infinite) ground set, and let $\underline{M}$ be an unoriented infinite [matroid](../representability-of-matroids/matroids-given-by-rank-functions.md) on $E$ in the sense of Bruhn, Diestel, Kriesell, Pendavingh, and Wollan (2013), meaning its circuit family satisfies (C1), (C2), infinite multi-circuit elimination (C3), and the maximality axiom (CM), ensuring an unoriented dual matroid $(\underline{M})^*$ on $E$.

A pair $(\mathcal{C}, \mathcal{C}^*)$ of subsets of $\{+, -, 0\}^E$ is an **orthogonal dual pair of signed circuits and cocircuits** over $\underline{M}$ (defining an **infinite oriented matroid** $M = (E, \mathcal{C}, \mathcal{C}^*)$ in the dual-pair sense of Dress 1986 and Wenzel 2021) if:

- **(O0)** $0 \notin \mathcal{C}$ and $0 \notin \mathcal{C}^*$.
- **(O1) Symmetry:** $-\mathcal{C} = \mathcal{C}$ and $-\mathcal{C}^* = \mathcal{C}^*$.
- **(O2) Underlying matroid support:** the support families $\{\underline{X} : X \in \mathcal{C}\}$ and $\{\underline{Y} : Y \in \mathcal{C}^*\}$ equal the circuit families of $\underline{M}$ and $(\underline{M})^*$, respectively, and every circuit support $C$ of $\underline{M}$ (resp. cocircuit support $D$ of $(\underline{M})^*$) determines a unique opposite pair $\pm X \in \mathcal{C}$ (resp. $\pm Y \in \mathcal{C}^*$).
- **(O3) Signed orthogonality:** every $X \in \mathcal{C}$ and $Y \in \mathcal{C}^*$ satisfy [signed orthogonality](../oriented-matroid-axioms-and-duality/signed-sets-composition-and-orthogonality.md) $X \perp Y$.

In Dress's (1986) finite-intersection theory, one additionally restricts to pairs where $|\underline{X} \cap \underline{Y}| < \infty$ for all $(X, Y) \in \mathcal{C} \times \mathcal{C}^*$ (which automatically holds when $M$ is [finitary](finitary-infinite-oriented-matroids.md) or cofinitary). Removing that finiteness restriction allows wild infinite oriented matroids, in which a circuit and a cocircuit may meet in an infinite set, over finitary fuzzy rings (Wenzel 2021), with induced orthogonal complements $\mathcal{L} := \mathcal{C}^\perp$ (covectors) and $\mathcal{V} := (\mathcal{C}^*)^\perp$ (vectors).

## Depends on

- [Signed sets, composition, and signed orthogonality](../oriented-matroid-axioms-and-duality/signed-sets-composition-and-orthogonality.md)
- [Finitary infinite oriented matroids](finitary-infinite-oriented-matroids.md)
- [Matroids](../representability-of-matroids/matroids-given-by-rank-functions.md)

## Proof depends on

None.

## Sources

- Henning Bruhn, Reinhard Diestel, Matthias Kriesell, Rudi Pendavingh, and Paul Wollan, "Axioms for infinite matroids", *Advances in Mathematics* 239 (2013), 18–46, <https://doi.org/10.1016/j.aim.2013.01.011>; read as arXiv:1003.3919v3, §1.4, <https://arxiv.org/abs/1003.3919v3>.
- Andreas W. M. Dress, "Duality theory for finite and infinite matroids with coefficients", *Advances in Mathematics* 59(2) (1986), 97–123, §§1–3, <https://doi.org/10.1016/0001-8708(86)90047-2>.
- Walter Wenzel, "Dual Pairs of Matroids with Coefficients in Finitary Fuzzy Rings of Arbitrary Rank", *Mathematica Pannonica* 27_NS1(1) (2021), 48–60, <https://doi.org/10.1556/314.2020.00006>.
