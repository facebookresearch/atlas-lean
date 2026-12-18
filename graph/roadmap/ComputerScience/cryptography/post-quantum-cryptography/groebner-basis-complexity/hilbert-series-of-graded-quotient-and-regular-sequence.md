# Hilbert series of a graded quotient by a regular sequence

If $f_1, \dots, f_m$ is a homogeneous regular sequence of positive degrees $d_1, \dots, d_m$ in $R = k[x_1, \dots, x_n]$, the Hilbert series of the graded quotient $R / \langle f_1, \dots, f_m \rangle$ is the rational function $\prod_{i=1}^m (1 - t^{d_i}) / (1 - t)^n$.

Let $k$ be a field, $n \ge 1$, and $R = k[x_1, \dots, x_n]$ with the standard grading $\deg(x_j) = 1$. For any homogeneous ideal $I \subseteq R$, the Hilbert series of the graded $k$-algebra $R / I = \bigoplus_{d \ge 0} (R/I)_d$ is the formal power series

$$
H_{R/I}(t) = \sum_{d=0}^{\infty} \dim_k (R/I)_d \, t^d \in \mathbb{Z}[[t]].
$$

**Theorem.** Let $f_1, \dots, f_m \in R$ ($0 \le m \le n$) be a homogeneous regular sequence with positive degrees $d_i = \deg(f_i) \ge 1$, and set $I = \langle f_1, \dots, f_m \rangle$. Then

$$
H_{R/I}(t) = \frac{\prod_{i=1}^m (1 - t^{d_i})}{(1 - t)^n}.
$$

In particular, when $m = n$ the quotient $R/I$ is Artinian with finite total dimension $\dim_k(R/I) = \prod_{i=1}^n d_i$ and top nonzero graded piece in degree $\sum_{i=1}^n (d_i - 1)$.

## Proof sketch

Induct on $m$. For $m = 0$, $\dim_k R_d = \binom{n + d - 1}{d}$, whose generating function is $(1 - t)^{-n}$. For the inductive step from $I_{i-1} = \langle f_1, \dots, f_{i-1} \rangle$ to $I_i = I_{i-1} + \langle f_i \rangle$, regularity of $f_i$ modulo $I_{i-1}$ yields for every degree $d \ge 0$ a short exact sequence of finite-dimensional $k$-vector spaces $0 \to (R/I_{i-1})_{d - d_i} \xrightarrow{\cdot f_i} (R/I_{i-1})_d \to (R/I_i)_d \to 0$ (taking negative-degree pieces to be zero). Taking dimensions and multiplying by $t^d$ gives $H_{R/I_i}(t) = (1 - t^{d_i}) H_{R/I_{i-1}}(t)$. For $m = n$, canceling $(1 - t)^n$ leaves the polynomial $\prod_{i=1}^n (1 + t + \dots + t^{d_i - 1})$ of degree $\sum (d_i - 1)$ and value $\prod d_i$ at $t = 1$.

## Depends on

- [Regular sequence on a module](../../../../RingTheory/local-rings/regular-sequence.md)
- [Hilbert Series](../../../../RingTheory/syzygies-and-resolutions/hilbert-series-of-graded-modules/multigraded-hilbert-series/hilbert-series.md)
- [Hilbert Function](../../../../RingTheory/syzygies-and-resolutions/hilbert-functions-and-gotzmann-persistence/projective-hilbert-growth/hilbert-function.md)

## Proof depends on

- [Regular sequence on a module](../../../../RingTheory/local-rings/regular-sequence.md)
- [Hilbert Series](../../../../RingTheory/syzygies-and-resolutions/hilbert-series-of-graded-modules/multigraded-hilbert-series/hilbert-series.md)
- [Hilbert Function](../../../../RingTheory/syzygies-and-resolutions/hilbert-functions-and-gotzmann-persistence/projective-hilbert-growth/hilbert-function.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Sources

- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in Mathematics 150, Springer, 1995, Section 10.4 and Corollary 17.5 ([DOI 10.1007/978-1-4612-5350-1](https://doi.org/10.1007/978-1-4612-5350-1)).
- M. Bardet, J.-C. Faugère, and B. Salvy, "On the complexity of the $F_5$ Gröbner basis algorithm", *Journal of Symbolic Computation* 70, 2015, Section 2 ([DOI 10.1016/j.jsc.2014.09.025](https://doi.org/10.1016/j.jsc.2014.09.025)).
