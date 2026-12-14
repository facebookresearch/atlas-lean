# Cohen–Lee–Song linear programming in current matrix multiplication time

Cohen, Lee and Song showed that a linear program with $n$ variables and at most $n$ equality constraints can be solved to accuracy $\delta$ in expected time $(n^{\omega} + n^{2.5-\alpha/2} + n^{2+1/6})$ up to $n^{o(1)}$ and $\log(n/\delta)$ factors, which is the current matrix multiplication time.

**Theorem (Cohen, Lee and Song, 2021).** Let $\omega$ be the matrix multiplication exponent and $\alpha$ the dual matrix multiplication exponent. Consider $\min\{c^{\mathsf T} x : A x = b,\ x \ge 0\}$ with $A \in \mathbb{R}^{d \times n}$ of full row rank $d \le n$, whose feasible region is bounded with $\lVert x \rVert_1 \le R$ for every feasible $x$ and has nonempty relative interior. There is a randomized algorithm that, for every $\delta \in (0, 1]$, outputs $x \ge 0$ with

$$
c^{\mathsf T} x \le \min_{A y = b,\ y \ge 0} c^{\mathsf T} y + \delta\, \lVert c \rVert_{\infty} R \quad \text{and} \quad \lVert A x - b \rVert_1 \le \delta \Big( R \sum_{i,j} |A_{ij}| + \lVert b \rVert_1 \Big),
$$

in expected time

$$
\big( n^{\omega} + n^{2.5 - \alpha/2} + n^{2 + 1/6} \big)\, n^{o(1)} \log(n/\delta),
$$

counting arithmetic operations on real numbers. For the known bounds on $\omega$ and $\alpha$ this is $n^{\omega + o(1)} \log(n/\delta)$.

## Expansion

The algorithm is a short-step central path method that takes $\widetilde{O}(\sqrt{n} \log(n/\delta))$ steps, but replaces exact Newton steps by steps computed from a slowly changing approximation of the scaling matrix $A X S^{-1} A^{\mathsf T}$. Two ingredients give the amortized running time. A stochastic central path analysis shows that sampling the Newton direction coordinatewise, with a carefully controlled variance, keeps the iterate near the central path in an exponential (soft-max) potential. A projection-maintenance data structure updates the inverse of the scaling matrix lazily: only coordinates whose scaling changed by a constant factor are refreshed, by fast rectangular matrix multiplication, and the potential bound limits how many coordinates change per step.

The proof combines the robust central path analysis with the amortized cost of the data structure, which is where $\omega$, $\alpha$ and the term $n^{2+1/6}$ enter.

Key unstated prerequisites needed before this node is ready for formalization:

- The central path of a linear program and the standard short-step path-following analysis with $O(\sqrt{n})$ iterations per constant-factor reduction of the duality gap.
- A robust central path lemma: approximate Newton steps with bounded multiplicative error in each coordinate keep a soft-max potential bounded.
- The rectangular matrix multiplication bounds defining $\omega$ and $\alpha$, and the resulting cost of rank-$r$ updates of an $n \times n$ inverse.
- A projection-maintenance data structure with amortized update cost expressed through $\omega$ and $\alpha$.

## Depends on

- [Matrix multiplication exponent](../../../TheoryOfComputation/algebraic-complexity/matrix-multiplication-exponent/matrix-multiplication-exponent.md)
- [Dual matrix multiplication exponent](../../../TheoryOfComputation/algebraic-complexity/matrix-multiplication-exponent/dual-matrix-multiplication-exponent.md)

## Proof depends on

- [Matrix multiplication exponent](../../../TheoryOfComputation/algebraic-complexity/matrix-multiplication-exponent/matrix-multiplication-exponent.md)
- [Dual matrix multiplication exponent](../../../TheoryOfComputation/algebraic-complexity/matrix-multiplication-exponent/dual-matrix-multiplication-exponent.md)
- [Existence and uniqueness of the central path of a linear program](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/central-path-of-a-linear-program.md)
- [Strong linear programming duality](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/strong-linear-programming-duality.md)

## Sources

- M. B. Cohen, Y. T. Lee and Z. Song, "Solving linear programs in the current matrix multiplication time", Journal of the ACM 68(1) (2021), Art. 3, 1–39, [https://doi.org/10.1145/3424305](https://doi.org/10.1145/3424305) (main theorem, stated in the introduction).
