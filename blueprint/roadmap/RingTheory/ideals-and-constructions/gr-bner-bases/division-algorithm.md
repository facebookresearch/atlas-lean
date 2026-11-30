# Division algorithm for multivariate polynomials

Let $R$ be a commutative ring, $\preceq$ a [monomial order](monomial-order.md) and
$(b_i)_{i \in \iota}$ a family of polynomials in $R[x_j : j \in \sigma]$ whose leading
coefficients are units. For every polynomial $f$ there are polynomials $g_i$, only finitely many
nonzero, and a remainder $r$ such that

1. $f = \sum_i g_i b_i + r$;
2. the leading monomial of each $b_i g_i$ is $\preceq$ that of $f$;
3. no monomial occurring in $r$ is divisible by the leading monomial of any $b_i$.

Over a field the hypothesis on leading coefficients only excludes $b_i = 0$. Division by a
[Gröbner basis](is-groebner-basis.md) then decides
[ideal membership](mem-iff-remainder-eq-zero.md).

## Sources

- B. Hassett, *Math 465 Lecture Notes*, Brown University, 2002, Lecture 3, Algorithms 3.1 and 3.7 (https://www.math.brown.edu/bhassett/teaching/465spring02/).
