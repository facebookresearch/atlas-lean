# Graded reverse lexicographic monomial order

The graded reverse lexicographic (grevlex) order on exponent vectors $\mathbb{N}^n$ compares total degree first and breaks ties by declaring the vector with the smaller rightmost differing coordinate to be larger.

Let $n \ge 1$ and order the variables $x_1 > x_2 > \dots > x_n$ in the polynomial ring $k[x_1, \dots, x_n]$ over a field $k$. For exponent vectors $\alpha = (\alpha_1, \dots, \alpha_n)$ and $\beta = (\beta_1, \dots, \beta_n)$ in $\mathbb{N}^n$, write $|\alpha| = \sum_{i=1}^n \alpha_i$ for the total degree. We define the *graded reverse lexicographic order* (also called *degree reverse lexicographic*, or $\mathrm{DRL}$) $\prec_{\mathrm{grevlex}}$ by setting $\alpha \prec_{\mathrm{grevlex}} \beta$ when either

$$
|\alpha| < |\beta|,
$$

or $|\alpha| = |\beta|$ and the rightmost nonzero entry of $\beta - \alpha$ is negative, meaning there exists $j \in \{1, \dots, n\}$ such that $\alpha_j > \beta_j$ and $\alpha_r = \beta_r$ for all $r > j$.

This relation is a degree-compatible monomial order on $\mathbb{N}^n$: it is a well-order extending the componentwise order and compatible with vector addition. For every homogeneous polynomial $f \in k[x_1, \dots, x_n]$, $\mathrm{LM}_{\mathrm{grevlex}}(f)$ is divisible by $x_n$ if and only if every term of $f$ is divisible by $x_n$, so by the Bayer–Stillman criterion $x_n$ is a non-zerodivisor on $k[x]/\mathrm{in}_{\mathrm{grevlex}}(I)$ whenever $x_n$ is a non-zerodivisor on $k[x]/I$ for a homogeneous ideal $I$.

## Depends on

- [Monomial order](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/monomial-order.md)

## Proof depends on

None.

## Sources

- D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Springer, 2015, Chapter 2, Section 2, Definition 6 ([DOI 10.1007/978-3-319-16721-3](https://doi.org/10.1007/978-3-319-16721-3)).
- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in Mathematics 150, Springer, 1995, Section 15.2 and Proposition 15.12 ([DOI 10.1007/978-1-4612-5350-1](https://doi.org/10.1007/978-1-4612-5350-1)).
