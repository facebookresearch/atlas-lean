# Dyer–Frieze: exact volume of a polytope is #P-hard

Computing the exact volume of a polytope is #P-hard, both when it is given by its facet inequalities and when it is given by its list of vertices; the hardness already holds for the unit cube cut by a single halfspace.

**Theorem (Dyer and Frieze, 1988).** Inputs are rational numbers encoded in binary, and hardness is with respect to polynomial-time Turing reductions. (1) The following function is #P-hard: given $n \ge 1$, nonnegative integers $a_1, \dots, a_n$ and a rational number $b$, output the volume of the polytope $P(a, b) = \{x \in [0,1]^n : a_1 x_1 + \cdots + a_n x_n \le b\}$. Consequently, computing the volume of a bounded polyhedron $\{x \in \mathbb{R}^n : Ax \le b\}$ given by a rational matrix $A$ and vector $b$ (here with $2n + 1$ inequalities) is #P-hard. (2) Computing the volume of $\mathrm{conv}\{v_1, \dots, v_m\} \subseteq \mathbb{R}^n$ given the rational points $v_1, \dots, v_m$ is also #P-hard. In both representations the problem is as hard as computing the permanent of a $0$-$1$ matrix.

## Expansion

One way to see part (1) is through the explicit inclusion–exclusion formula: for positive integers $a_i$, $\mathrm{vol}\, P(a, t) = \frac{1}{n! \prod_i a_i} \sum_{S \subseteq [n]} (-1)^{|S|} (t - a(S))_+^n$, where $a(S) = \sum_{i \in S} a_i$ and $u_+ = \max(u, 0)$. Hence $F(t) = \mathrm{vol}\, P(a, t)$ is a polynomial of degree at most $n$ on every open interval between consecutive integers, and across an integer $t_0$ the polynomial pieces differ by $\frac{N(t_0)}{n! \prod_i a_i} (t - t_0)^n$ with the signed count $N(t_0) = \sum_{S : a(S) = t_0} (-1)^{|S|}$. Evaluating $F$ at $n + 1$ rational points on each side of $t_0$ and interpolating recovers $N(t_0)$ with $2n + 2$ oracle calls.

To count subsets with a prescribed sum, which is #P-complete (#Subset-Sum), replace each $a_i$ by $a_i' = (n+1) a_i + 1$: then $a'(S) = (n+1) a(S) + |S|$ with $0 \le |S| \le n$, so the signed count at $t_0 = (n+1) s + k$ equals $(-1)^k$ times the number of $k$-element subsets with $a(S) = s$, and summing absolute values over $k = 0, \dots, n$ gives $\#\{S : a(S) = s\}$. The transformed numbers have polynomial bit length, so this is a polynomial-time Turing reduction. Part (2), for polytopes presented by their vertices, is proved in the paper by a separate reduction; in general neither representation can be converted into the other in polynomial time, so the two statements are independent.

Key unstated prerequisites needed before this node is ready for formalization:

- The #P-completeness of counting subset-sum solutions (or of the $0$-$1$ permanent) under polynomial-time reductions
- The inclusion–exclusion formula for the volume of a cube truncated by a halfspace
- Lagrange interpolation of polynomials from $n + 1$ exact rational values
- H- and V-representations of polytopes (Minkowski–Weyl)

## Depends on

- [Minkowski–Weyl decomposition theorem for polyhedra](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/minkowski-weyl-polyhedron-decomposition.md)
- [The permanent is #P-complete (Valiant)](../../../../TheoryOfComputation/counting-complexity/complexity-of-the-permanent/permanent-sharp-p-complete.md)

## Proof depends on

- [Minkowski–Weyl decomposition theorem for polyhedra](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/minkowski-weyl-polyhedron-decomposition.md)
- [The permanent is #P-complete (Valiant)](../../../../TheoryOfComputation/counting-complexity/complexity-of-the-permanent/permanent-sharp-p-complete.md)

## Sources

- M. E. Dyer and A. M. Frieze, "On the complexity of computing the volume of a polyhedron", *SIAM Journal on Computing* 17(5) (1988), 967–974, [https://doi.org/10.1137/0217060](https://doi.org/10.1137/0217060) (main theorem, stated in the abstract and introduction).
