# Gröbner-basis solving-degree complexity over finite fields

Computing a grevlex Gröbner basis of a homogeneous regular or semi-regular system of $m$ equations in $n$ variables via matrix $F_5$ up to degree $D = d_{\mathrm{reg}}$ takes $O\bigl(m \, D \binom{n + D - 1}{D}^\omega\bigr)$ operations over a field $k$, and $O\bigl(m \, D (\sum_{j=0}^D \binom{n}{j})^\omega\bigr)$ over $\mathbb{F}_2$.

Let $k$ be a field, $n \ge 1$, and $F = (f_1, \dots, f_m) \subset k[x_1, \dots, x_n]$ a homogeneous regular sequence (for $m = n$, in simultaneous Noether position) or semi-regular sequence (for $m > n$) with degree of regularity $D = d_{\mathrm{reg}}(\langle F \rangle) < \infty$. Let $\omega \in [2, 3]$ be a feasible matrix-multiplication exponent over $k$.

**Theorem (Bardet, 2004; Bardet–Faugère–Salvy–Spaenlehauer, 2013; Bardet–Faugère–Salvy, 2015).**

1. **Homogeneous field systems:** Row-reducing the degree-$d$ matrix-$F_5$ Macaulay submatrices for $1 \le d \le D$ computes a grevlex Gröbner basis of $\langle F \rangle$ in at most

$$
O\!\left(m \, D \binom{n + D - 1}{D}^{\omega}\right)
$$

arithmetic operations in $k$ (and in $O\!\left(m \, D \binom{n + D}{D}^{\omega}\right)$ operations when computing over the affine homogenization in $n + 1$ variables).
2. **Boolean ($\mathbb{F}_2$) semi-regular systems:** When working in the Boolean quotient $\mathbb{F}_2[x_1, \dots, x_n] / \langle x_1^2 - x_1, \dots, x_n^2 - x_n \rangle$ at degree $D = d_{\mathrm{reg}}$, restricting to squarefree monomials reduces the column count to $N_{\le D} = \sum_{j=0}^D \binom{n}{j}$, giving an operation count of

$$
O\!\left(m \, D \left(\sum_{j=0}^D \binom{n}{j}\right)^{\omega}\right)
$$

bit operations.

## Proof sketch

At each degree $1 \le d \le D$, the homogeneous Macaulay matrix $\mathcal{M}_d(F)$ has $N_d = \binom{n + d - 1}{d}$ columns over $k$ (respectively at most $\sum_{j=0}^d \binom{n}{j}$ squarefree columns over $\mathbb{F}_2$). By Lazard's equivalence and the $F_5$ signature criterion, on a regular or semi-regular sequence all retained rows below $d_{\mathrm{reg}}$ are linearly independent, so the reduced matrix-$F_5$ matrix at degree $d$ has at most $N_d$ rows for $d < D$ and at most $m N_{D-1} \le m N_D$ rows at $d = D$. Computing reduced row echelon form at degree $d$ costs $O(m N_d^{\omega})$ field operations, and summing over $1 \le d \le D$ gives the stated bound.

## Depends on

- [Macaulay matrix of a polynomial system](macaulay-matrix.md)
- [Lazard's equivalence between Macaulay reduction and Gröbner bases](lazard-macaulay-groebner-equivalence.md)
- [Faugère's F5 signature criterion and zero-reduction avoidance](f5-signature-criterion.md)
- [Degree of regularity of a semi-regular sequence via Hilbert series](degree-of-regularity-hilbert-series-formula.md)

## Proof depends on

- [Macaulay matrix of a polynomial system](macaulay-matrix.md)
- [Lazard's equivalence between Macaulay reduction and Gröbner bases](lazard-macaulay-groebner-equivalence.md)
- [Faugère's F5 signature criterion and zero-reduction avoidance](f5-signature-criterion.md)
- [Degree of regularity of a semi-regular sequence via Hilbert series](degree-of-regularity-hilbert-series-formula.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Sources

- M. Bardet, J.-C. Faugère, and B. Salvy, "On the complexity of the $F_5$ Gröbner basis algorithm", *Journal of Symbolic Computation* 70, 2015, Theorem 2 (regular sequences in simultaneous Noether position) ([DOI 10.1016/j.jsc.2014.09.025](https://doi.org/10.1016/j.jsc.2014.09.025)).
- M. Bardet, *Étude des systèmes algébriques surdéterminés. Applications aux codes correcteurs et à la cryptographie*, PhD thesis, Université Paris 6, 2004, Chapter 3 (semi-regular sequences).
- M. Bardet, J.-C. Faugère, B. Salvy, and P.-J. Spaenlehauer, "On the complexity of solving quadratic Boolean systems", *Journal of Complexity* 29(1), 2013, Theorem 2 ([DOI 10.1016/j.jco.2012.07.001](https://doi.org/10.1016/j.jco.2012.07.001)).
