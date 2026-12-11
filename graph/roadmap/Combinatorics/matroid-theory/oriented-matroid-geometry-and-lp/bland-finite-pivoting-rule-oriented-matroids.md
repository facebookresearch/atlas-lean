# Finite pivoting rule for oriented-matroid linear programs

On any finite oriented-matroid linear program admitting a basis with $f \in B$ and $g \notin B$, the smallest-index criss-cross pivoting rule visits no basis twice and terminates in finitely many pivots with an optimal complementary pair or an infeasibility certificate, without requiring realizability.

Let $(M, g, f)$ be a finite [oriented-matroid linear program](oriented-matroid-linear-program.md) on $E = \tilde{E} \sqcup \{g, f\}$ ($g \neq f$) equipped with a linear ordering on $\tilde{E}$, and suppose $M$ admits an admissible basis $B_0$ with $f \in B_0$ and $g \notin B_0$. Define the **smallest-index criss-cross pivoting rule** (Terlaky 1987, building on Bland 1977) starting from $B := B_0$. At the current admissible basis $B$, let $X = C(B, g)$ (oriented with $X(g) = +$) and $Y = C^*(B, f)$ (oriented with $Y(f) = +$), and form the violation set

$$
I(B) = \{e \in B \cap \tilde{E} : X(e) = -\} \cup \{e \in \tilde{E} \setminus B : Y(e) = -\}.
$$

- **Optimal termination:** if $I(B) = \emptyset$, stop; $(X, Y)$ is an optimal complementary pair.
- **Primal-violation pivot ($k \in B$):** if $I(B) \neq \emptyset$ and $k = \min I(B) \in B$ (so $X(k) = -$), form $W = C^*(B, k)$ oriented with $W(k) = +$ (so $W(g) = +$ and $W(f) = 0$). If $W(j) \ge 0$ for all $j \in \tilde{E} \setminus B$, stop; $W$ is a primal infeasibility certificate. Otherwise choose $l = \min\{j \in \tilde{E} \setminus B : W(j) = -\}$ and pivot to $B' = (B \setminus \{k\}) \cup \{l\}$.
- **Dual-violation pivot ($k \notin B$):** if $I(B) \neq \emptyset$ and $k = \min I(B) \notin B$ (so $Y(k) = -$), form $Z = C(B, k)$ oriented with $Z(k) = +$ (so $Z(f) = +$ and $Z(g) = 0$). If $Z(j) \ge 0$ for all $j \in B \cap \tilde{E}$, stop; $Z$ is a primal unboundedness ray (dual infeasibility certificate). Otherwise choose $l = \min\{j \in B \cap \tilde{E} : Z(j) = -\}$ and pivot to $B' = (B \setminus \{l\}) \cup \{k\}$.

Then every pivot preserves admissibility ($f \in B', g \notin B'$), no basis is visited twice, and the algorithm terminates in finitely many pivots with an optimal complementary pair, a primal infeasibility certificate, or a dual infeasibility certificate, without requiring realizability or Euclideanity of $M$.

## Depends on

- [Oriented-matroid linear program](oriented-matroid-linear-program.md)
- [Covector, vector, and tope axioms for oriented matroids](../oriented-matroid-axioms-and-duality/covector-and-tope-axioms.md)

## Proof depends on

- [Oriented-matroid linear program](oriented-matroid-linear-program.md)
- [Cryptomorphic equivalence of circuits, vectors, covectors, and topes](../oriented-matroid-axioms-and-duality/cryptomorphic-equivalence-circuits-vectors-covectors.md)
- [Signed sets, composition, and signed orthogonality](../oriented-matroid-axioms-and-duality/signed-sets-composition-and-orthogonality.md)

## Sources

- Robert G. Bland, "A combinatorial abstraction of linear programming", *Journal of Combinatorial Theory, Series B* 23(1) (1977), 33–57, Theorem 4.1, <https://doi.org/10.1016/0095-8956(77)90055-7>.
- Tamás Terlaky, "A finite crisscross method for oriented matroids", *Journal of Combinatorial Theory, Series B* 42(3) (1987), 319–327, Theorem 1, <https://doi.org/10.1016/0095-8956(87)90049-9>.
- Anders Björner, Michel Las Vergnas, Bernd Sturmfels, Neil White, and Günter M. Ziegler, *Oriented Matroids*, 2nd ed., Encyclopedia of Mathematics and Its Applications 46, Cambridge University Press, 1999, §10.2, Theorem 10.2.1, <https://doi.org/10.1017/CBO9780511586507>.
