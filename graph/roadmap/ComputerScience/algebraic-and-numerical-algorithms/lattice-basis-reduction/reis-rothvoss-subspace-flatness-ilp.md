# Reis–Rothvoss (log n)^{O(n)} integer programming via subspace flatness

Reis and Rothvoss prove the subspace flatness conjecture of Kannan and Lovász up to a polylogarithmic factor, constructively up to one more logarithm, and deduce that integer programming in $n$ variables can be solved in $(\log n)^{O(n)}$ time, improving the $n^{O(n)}$ bound of Kannan's algorithm.

**Theorem (Reis and Rothvoss, 2023).** (a) *Subspace flatness.* For every $n \ge 1$, every convex body $K \subseteq \mathbb{R}^n$ and every lattice $\Lambda \subseteq \mathbb{R}^n$ of rank $n$, there is a lattice subspace $W$ (a subspace spanned by vectors of the dual lattice, so that $\Pi_W(\Lambda)$ is a lattice) of dimension $d \ge 1$ with

$$
\mu(\Lambda, K) \le O\bigl(\log^3(2n)\bigr) \cdot \Bigl(\frac{\det \Pi_W(\Lambda)}{\operatorname{vol}_d \Pi_W(K)}\Bigr)^{1/d},
$$

where $\mu(\Lambda, K) = \min\{t \ge 0 : \Lambda + tK = \mathbb{R}^n\}$ is the covering radius and $\Pi_W$ the orthogonal projection onto $W$ (their Theorem 2); and a subspace satisfying the same inequality with $O(\log^4(2n))$ in place of $O(\log^3(2n))$ can be found by a randomized algorithm within the running-time budget of part (b) (their Theorem 3). (b) *Integer programming.* There is a randomized algorithm that, given $n \ge 2$, a convex body $K \subseteq \mathbb{R}^n$ by a separation oracle, and rationals $0 < r \le R$ and a rational point $x_0$ with $x_0 + r B^n \subseteq K \subseteq R B^n$, either outputs a point of $K \cap \mathbb{Z}^n$ or reports $K \cap \mathbb{Z}^n = \emptyset$, correctly with probability at least $1/2$, using $(\log n)^{O(n)}$ calls to the oracle and $(\log n)^{O(n)} \cdot \operatorname{poly}(\log(R/r) + \langle x_0, r, R\rangle)$ arithmetic operations on rationals of polynomially bounded encoding length (their Theorem 4). Each oracle call is charged unit cost, its answers are assumed to be rational with encoding length polynomial in the query's, and all computations are carried out with this bounded precision.

## Expansion

The integer programming algorithm follows Dadush's framework. Given $K$, the algorithm decides, up to the approximation allowed by the source, whether the covering radius $\mu = \mu(\mathbb{Z}^n, K)$ is small. If it is, a suitable shrinking of $K$ about an approximate center still has covering radius at most one, so it contains an integer point, which can be found by rounding after an ellipsoidal approximation. Otherwise the constructive part of (a) gives a lattice subspace $W$ of dimension $d \ge 1$ whose projected body $\Pi_W(K)$ is thin relative to $\Pi_W(\mathbb{Z}^n)$ in the precise sense of the inequality. Low volume alone does not bound the number of lattice points of $\Pi_W(\mathbb{Z}^n)$ in $\Pi_W(K)$ (a long thin rectangle can contain many collinear lattice points); the proof of Theorem 4 instead uses a lattice-point counting lemma that bounds $|\Pi_W(\mathbb{Z}^n) \cap \Pi_W(K)|$ through the volume of $\Pi_W(K)$ enlarged by a multiple of a covering-radius body, which by the flatness inequality and the covering-radius bound is at most $(\log n)^{O(d)}$. The algorithm recurses on the fibres $K \cap \Pi_W^{-1}(y)$ for these points $y$, each a convex body of dimension $n - d$, and the branching factors multiply to $(\log n)^{O(n)}$ over the recursion.

Part (a) combines the reverse Minkowski theorem of Regev and Stephens-Davidowitz, which bounds Gaussian masses (and hence numbers of short vectors) of lattices whose sublattices all have determinant at least one, with ellipsoidal approximations of $K$ from asymptotic convex geometry; the constructive version loses one more logarithmic factor.

Key unstated prerequisites needed before this node is ready for formalization:

- The covering radius $\mu(\Lambda, K)$, lattice subspaces and projected lattices.
- The reverse Minkowski theorem.
- Dadush's reduction from an algorithmic subspace flatness theorem to integer programming, including the lattice-point counting lemma for projected bodies used in the proof of Reis–Rothvoss Theorem 4.
- Ellipsoidal approximations of convex bodies and the oracle (separation) model with bounded-precision rational arithmetic.

## Depends on

None.

## Proof depends on

- [Reverse Minkowski theorem](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/reverse-minkowski-theorem/theorem-1-2.md)
- [The Lenstra–Lenstra–Lovász algorithm](the-lenstralenstralovasz-algorithm.md)

## Sources

- V. Reis and T. Rothvoss, "The Subspace Flatness Conjecture and Faster Integer Programming", 2023 IEEE 64th Annual Symposium on Foundations of Computer Science (FOCS 2023), 974–988, [https://doi.org/10.1109/focs57990.2023.00060](https://doi.org/10.1109/focs57990.2023.00060) (Theorem 2 (subspace flatness with factor $O(\log^3(2n))$), Theorem 3 (constructive version with factor $O(\log^4(2n))$) and Theorem 4 (integer programming in $(\log n)^{O(n)}$ time), stated in Section 1).
