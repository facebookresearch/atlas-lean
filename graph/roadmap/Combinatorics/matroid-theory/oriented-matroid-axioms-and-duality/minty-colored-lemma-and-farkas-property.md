# Minty's colored lemma and Farkas property for oriented matroids

For any 3-coloring of the ground set of a finite oriented matroid $M$ with a distinguished element $e$, either $e$ lies in a circuit respecting the coloring or $e$ lies in a cocircuit respecting the dual coloring, and never both; specializing all elements to one color gives the Farkas dichotomy.

Let $M = (E, \mathcal{C})$ be a finite oriented matroid with [exact dual](exact-dual-oriented-matroid.md) $M^* = (E, \mathcal{C}^*)$, and let $E = R \sqcup B \sqcup W$ be a partition of $E$ into three disjoint subsets (red, blue, and white) with a distinguished element $e \in R$. Then **exactly one** of the following two alternatives holds:

1. There exists a signed circuit $X \in \mathcal{C}$ such that $e \in X^+$, $X^+ \subseteq R \cup B$, and $X^- \subseteq B$ (that is, $X(e) = +$, $X(r) \in \{0, +\}$ for all $r \in R$, and $X(w) = 0$ for all $w \in W$).
2. There exists a signed cocircuit $Y \in \mathcal{C}^*$ such that $e \in Y^+$, $Y^+ \subseteq R \cup W$, and $Y^- \subseteq W$ (that is, $Y(e) = +$, $Y(r) \in \{0, +\}$ for all $r \in R$, and $Y(b) = 0$ for all $b \in B$).

In particular, setting $R = E$ and $B = W = \emptyset$ yields the **Farkas property** (or **Tucker dichotomy**): for every $e \in E$, either there exists a positive circuit $X \in \mathcal{C}$ with $e \in X^+$ and $X^- = \emptyset$, or there exists a positive cocircuit $Y \in \mathcal{C}^*$ with $e \in Y^+$ and $Y^- = \emptyset$, and never both. Consequently, $M$ is acyclic (admits no positive circuit) if and only if $M^*$ is totally cyclic (every element of $E$ belongs to a positive circuit of $M^*$).

## Depends on

- [Exact dual of a finite oriented matroid](exact-dual-oriented-matroid.md)
- [Signed sets, composition, and signed orthogonality](signed-sets-composition-and-orthogonality.md)

## Proof depends on

- [Exact dual of a finite oriented matroid](exact-dual-oriented-matroid.md)
- [Equivalence of weak and strong signed-circuit elimination](strong-and-weak-signed-circuit-elimination.md)
- [Signed sets, composition, and signed orthogonality](signed-sets-composition-and-orthogonality.md)

## Sources

- Anders Björner, Michel Las Vergnas, Bernd Sturmfels, Neil White, and Günter M. Ziegler, *Oriented Matroids*, 2nd ed., Encyclopedia of Mathematics and Its Applications 46, Cambridge University Press, 1999, §3.4, Theorem 3.4.4, Corollary 3.4.6, and Proposition 3.4.8, <https://doi.org/10.1017/CBO9780511586507>.
- Robert G. Bland and Michel Las Vergnas, "Orientability of matroids", *Journal of Combinatorial Theory, Series B* 24(1) (1978), 94–123, Theorem 3.1, <https://doi.org/10.1016/0095-8956(78)90080-1>.
- Robert G. Bland, "A combinatorial abstraction of linear programming", *Journal of Combinatorial Theory, Series B* 23(1) (1977), 33–57, Theorem 2.1, <https://doi.org/10.1016/0095-8956(77)90055-7>.
- Achim Bachem and Walter Kern, *Linear Programming Duality: An Introduction to Oriented Matroids*, Universitext, Springer, 1992, Ch. 4, <https://doi.org/10.1007/978-3-642-58152-6_4>.
