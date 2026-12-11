# Dress–Wenzel fuzzy rings and matroids with coefficients

A Dress–Wenzel fuzzy ring $(K; +; \cdot; \varepsilon; K_0)$ generalizes a commutative ring by adding a proper ideal $K_0$ of generalized zero sums, providing an algebraic coefficient domain for finite and infinite matroids, oriented matroids, and valuated matroids.

A **fuzzy ring** (in the sense of Dress 1986 and Dress–Wenzel 1991, 1992) is a quintuple $(K; +; \cdot; \varepsilon; K_0)$ consisting of a set $K$, binary operations $+$ and $\cdot$ on $K$, a distinguished element $\varepsilon \in K$, and a subset $K_0 \subseteq K$ satisfying:

- **(FR0)** $(K, +)$ and $(K, \cdot)$ are abelian semigroups with neutral elements $0$ and $1$, respectively.
- **(FR1)** $0 \cdot x = 0$ for all $x \in K$.
- **(FR2)** For all $x, y \in K$ and every unit $\alpha \in K^* := \{\beta \in K : 1 \in \beta \cdot K\}$, $\alpha \cdot (x + y) = \alpha \cdot x + \alpha \cdot y$.
- **(FR3)** $\varepsilon^2 = 1$.
- **(FR4)** $K_0$ is a proper semiring ideal: $0 \in K_0$, $1 \notin K_0$, $K_0 + K_0 \subseteq K_0$, and $K \cdot K_0 \subseteq K_0$.
- **(FR5)** For every unit $\alpha \in K^*$, $1 + \alpha \in K_0$ if and only if $\alpha = \varepsilon$.
- **(FR6)** For all $x_1, x_2, y_1, y_2 \in K$, if $x_1 + y_1 \in K_0$ and $x_2 + y_2 \in K_0$, then $x_1 \cdot x_2 + \varepsilon \cdot y_1 \cdot y_2 \in K_0$.
- **(FR7)** For all $x, y, z_1, z_2 \in K$, if $x + y \cdot (z_1 + z_2) \in K_0$, then $x + y \cdot z_1 + y \cdot z_2 \in K_0$.

The **sign fuzzy ring** $\mathbb{S}_{\mathrm{FR}}$ has underlying set $K = \{0, +1, -1, \omega\}$ with unit group $K^* = \{+1, -1\}$, $\varepsilon = -1$, ideal $K_0 = \{0, \omega\}$, usual multiplication extended by $0 \cdot \omega = 0$ and $(\pm 1)\cdot \omega = \omega = \omega \cdot \omega$, and addition given by $1 + 1 = 1$, $(-1) + (-1) = -1$, $1 + (-1) = \omega$, and $x + \omega = \omega$ for all $x \in K$. By Proposition B.1 of Baker–Bowler (read as arXiv:1709.09707v2, Appendix B, written by Oliver Lorscheid), every fuzzy ring $(K; +; \cdot; \varepsilon; K_0)$ is weakly isomorphic to the fuzzy ring $(\mathbb{N}[K^*]; +; \cdot; \varepsilon; K_0')$ with

$$
K_0' = \left\{\sum n_x x \in \mathbb{N}[K^*] : \sum n_x x \in K_0 \text{ as an element of } K\right\}.
$$

Over a fuzzy ring $K$, two vectors $r, s \in (K^* \cup \{0\})^E$ with finite intersection $|\underline{r} \cap \underline{s}| < \infty$ are **$K$-orthogonal** ($r \perp_K s$) if $\sum_{e \in \underline{r} \cap \underline{s}} r(e) \cdot s(e) \in K_0$; over $\mathbb{S}_{\mathrm{FR}}$, this coincides with [signed orthogonality](../oriented-matroid-axioms-and-duality/signed-sets-composition-and-orthogonality.md). A **matroid with coefficients in $K$** on a finite (or arbitrary) ground set $E$ is defined via $K$-valued Grassmann–Plücker functions (generalizing [chirotopes](../oriented-matroid-axioms-and-duality/chirotope-and-grassmann-plucker-axioms.md)) or via $K$-orthogonal dual families of circuit and cocircuit vectors in $(K^* \cup \{0\})^E$.

## Depends on

- [Signed sets, composition, and signed orthogonality](../oriented-matroid-axioms-and-duality/signed-sets-composition-and-orthogonality.md)
- [Chirotope and Grassmann–Plücker axioms](../oriented-matroid-axioms-and-duality/chirotope-and-grassmann-plucker-axioms.md)

## Proof depends on

None.

## Sources

- Andreas W. M. Dress, "Duality theory for finite and infinite matroids with coefficients", *Advances in Mathematics* 59(2) (1986), 97–123, §§1–2, <https://doi.org/10.1016/0001-8708(86)90047-2>.
- Andreas Dress and Walter Wenzel, "Grassmann–Plücker relations and matroids with coefficients", *Advances in Mathematics* 86(1) (1991), 68–110, §1, <https://doi.org/10.1016/0001-8708(91)90036-7>.
- Andreas W. M. Dress and Walter Wenzel, "Perfect matroids", *Advances in Mathematics* 91(2) (1992), 158–208, §1, <https://doi.org/10.1016/0001-8708(92)90015-D>.
- Matthew Baker and Nathan Bowler, "Matroids over partial hyperstructures", *Advances in Mathematics* 343 (2019), 821–863, <https://doi.org/10.1016/j.aim.2018.12.004>; read as arXiv:1709.09707v2, §2.7 and Appendix B (Proposition B.1), <https://arxiv.org/abs/1709.09707v2>.
