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

## Proof idea

Each pivot swaps a single basic and nonbasic element in $\tilde{E}$ with nonzero entry in the corresponding fundamental cocircuit or circuit, so $B'$ remains an admissible basis. Since $\underline{M}$ has finitely many bases, non-termination requires a cycle of bases $B_0, \dots, B_m = B_0$. Let $t \in \tilde{E}$ be the largest index that enters and leaves during the cycle; every $j > t$ is either permanently basic or permanently nonbasic throughout the cycle. At the basis $B_1$ where $t$ enters, either $t$ enters as $k = t$ (giving $Y^{(1)} = C^*(B_1, f)$ with $Y^{(1)}(f) = +, Y^{(1)}(t) = -, Y^{(1)}|_{<t} \ge 0$, and $X^{(1)} = C(B_1, g)$ with $X^{(1)}(g) = +, X^{(1)}(t) = 0, X^{(1)}|_{<t} \ge 0$) or $t$ enters as $l = t$ for some leaving $k < t$ (giving $W^{(1)} = C^*(B_1, k)$ with $W^{(1)}(f) = 0, W^{(1)}(g) = +, W^{(1)}(t) = -, W^{(1)}|_{<t} \ge 0$). Symmetrically, at the basis $B_2$ where $t$ leaves, either $t$ leaves as $k = t$ (giving $X^{(2)} = C(B_2, g)$ with $X^{(2)}(g) = +, X^{(2)}(t) = -, X^{(2)}|_{<t} \ge 0$, and $Y^{(2)} = C^*(B_2, f)$ with $Y^{(2)}(f) = +, Y^{(2)}(t) = 0, Y^{(2)}|_{<t} \ge 0$) or $t$ leaves as $l = t$ for some entering $k' < t$ (giving $Z^{(2)} = C(B_2, k')$ with $Z^{(2)}(g) = 0, Z^{(2)}(f) = +, Z^{(2)}(t) = -, Z^{(2)}|_{<t} \ge 0$). In the three pairs $(Z^{(2)}, W^{(1)})$, $(Z^{(2)}, Y^{(1)})$, and $(X^{(2)}, W^{(1)})$, direct signed orthogonality fails immediately: on $j > t$ the coordinatewise product vanishes, on $j < t$ it is nonnegative, at $t$ it is $(-)(-) = +$, and on $\{g, f\}$ every nonzero product is $+$. In the fourth case ($k = t$ at both $B_1$ and $B_2$), apply covector elimination (L3) to $Y^{(1)}$ and $-Y^{(2)}$ at $f$ to obtain a covector $U \in \mathcal{L}(M)$ with $U(f) = 0$, $U(t) = -$ (since $Y^{(1)}(t) = -, -Y^{(2)}(t) = 0$), and $U(j) = 0$ on permanently basic $j > t$. For every $j < t$ with $X^{(2)}(j) = +$, complementarity $X^{(2)} \cdot Y^{(2)} = 0$ gives $Y^{(2)}(j) = 0$, so $U(j) = Y^{(1)}(j) \ge 0$; thus if $U(g) \in \{0, +\}$, then $X^{(2)} \cdot U \ge 0$ everywhere and $X^{(2)}(t) U(t) = +$, contradicting $X^{(2)} \perp U$. Hence $U(g) = -$; but for every $j < t$ with $X^{(1)}(j) = +$, complementarity $X^{(1)} \cdot Y^{(1)} = 0$ gives $Y^{(1)}(j) = 0$, so $U(j) = -Y^{(2)}(j) \le 0$, making $X^{(1)} \cdot U \le 0$ everywhere with $X^{(1)}(g) U(g) = -$, contradicting $X^{(1)} \perp U$.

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
- Komei Fukuda and Tamás Terlaky, "Linear complementarity and oriented matroids", *Journal of the Operations Research Society of Japan* 35(1) (1992), 45–61, <https://doi.org/10.15807/jorsj.35.45>.
