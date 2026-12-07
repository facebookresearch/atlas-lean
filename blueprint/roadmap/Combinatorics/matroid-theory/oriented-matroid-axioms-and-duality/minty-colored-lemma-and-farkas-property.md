# Minty's colored lemma and Farkas property for oriented matroids

For any 3-coloring of the ground set of a finite oriented matroid $M$ with a distinguished element $e$, either $e$ lies in a circuit respecting the coloring or $e$ lies in a cocircuit respecting the dual coloring, and never both; specializing all elements to one color gives the Farkas dichotomy.

Let $M = (E, \mathcal{C})$ be a finite oriented matroid with [exact dual](exact-dual-oriented-matroid.md) $M^* = (E, \mathcal{C}^*)$, and let $E = R \sqcup B \sqcup W$ be a partition of $E$ into three disjoint subsets (red, blue, and white) with a distinguished element $e \in R$. Then **exactly one** of the following two alternatives holds:

1. There exists a signed circuit $X \in \mathcal{C}$ such that $e \in X^+$, $X^+ \subseteq R \cup B$, and $X^- \subseteq B$ (that is, $X(e) = +$, $X(r) \in \{0, +\}$ for all $r \in R$, and $X(w) = 0$ for all $w \in W$).
2. There exists a signed cocircuit $Y \in \mathcal{C}^*$ such that $e \in Y^+$, $Y^+ \subseteq R \cup W$, and $Y^- \subseteq W$ (that is, $Y(e) = +$, $Y(r) \in \{0, +\}$ for all $r \in R$, and $Y(b) = 0$ for all $b \in B$).

In particular, setting $R = E$ and $B = W = \emptyset$ yields the **Farkas property** (or **Tucker dichotomy**): for every $e \in E$, either there exists a positive circuit $X \in \mathcal{C}$ with $e \in X^+$ and $X^- = \emptyset$, or there exists a positive cocircuit $Y \in \mathcal{C}^*$ with $e \in Y^+$ and $Y^- = \emptyset$, and never both. Consequently, $M$ is acyclic (admits no positive circuit) if and only if $M^*$ is totally cyclic (every element of $E$ belongs to a positive circuit of $M^*$).

## Proof idea

Mutual exclusivity is immediate from signed orthogonality $X \perp Y$: if both $X$ and $Y$ existed, then $\underline{X} \cap \underline{Y} \subseteq R$ would contain $e$ with $X(e)Y(e) = +$ and satisfy $X(r)Y(r) \in \{0, +\}$ for all $r \in R$, contradicting $X \perp Y$. For existence, proceed by induction on $|R| \ge 1$. When $R = \{e\}$, let $I$ be a maximal independent subset of $B$: if $e$ lies in the closure of $I$, the fundamental circuit $X$ of $e$ over $I$ (oriented with $X(e) = +$) satisfies (1); otherwise extending $I \cup \{e\}$ to a basis of $E$ gives a fundamental cocircuit $Y$ of $e$ disjoint from $B$ (oriented with $Y(e) = +$), satisfying (2). For $|R| \ge 2$, choose $f \in R \setminus \{e\}$ and apply the induction hypothesis twice: once with $f$ recolored blue ($R' = R \setminus \{f\}, B' = B \cup \{f\}, W' = W$) and once with $f$ recolored white ($R'' = R \setminus \{f\}, B'' = B, W'' = W \cup \{f\}$). If the first instance yields a cocircuit $Y$ (which is zero on $B' \ni f$), then $Y$ already satisfies (2); if it yields a circuit $X_1$ with $X_1(f) \ge 0$, then $X_1$ satisfies (1). Symmetrically, if the second instance yields a circuit $X$ (zero on $W'' \ni f$) or a cocircuit $Y_1$ with $Y_1(f) \ge 0$, we are done. In the only remaining case, we obtain both $X_1 \in \mathcal{C}$ with $X_1(e) = +, X_1(f) = -$ (nonnegative on $R \setminus \{f\}$, zero on $W$) and $Y_1 \in \mathcal{C}^*$ with $Y_1(e) = +, Y_1(f) = -$ (nonnegative on $R \setminus \{f\}$, zero on $B$). Then $X_1(e)Y_1(e) = +$, $X_1(f)Y_1(f) = (-)(-) = +$, and $X_1(r)Y_1(r) \in \{0, +\}$ on $R \setminus \{e, f\}$, contradicting $X_1 \perp Y_1$.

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
