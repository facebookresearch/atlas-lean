# Corr Series

The polynomial $c(x) = \sum_r x^{|A| - r}$, the sum over the $1 \le r \le |A|$ such that the length-$r$ suffix of $A$ equals its length-$r$ prefix, as a power series in $\mathbb{Z}[[x]]$.

## Remarks

Odlyzko (Section 3) defines the correlation $XY$ of words $X$ and $Y$ as a binary string as long as X: its i-th bit from the left is found by setting Y below X with the first character of Y under the i-th character of X and testing whether X and Y agree wherever they overlap. The autocorrelation of X is XX, its correlation with itself; the bit string is read as a polynomial in t, with its leftmost bit the most significant (Section 3); the page's $c(x)$ is that polynomial for $X = Y = A$ with its coefficients reversed, see the Expansion.

## Expansion

Derived here, not stated in the source: placing $A$ under itself from its $i$-th character overlaps its length-$(|A| - i + 1)$ suffix and prefix, so the $i$-th bit of $AA$ is $1$ exactly when $r = |A| - i + 1$ is in the sum's range, and $AA_t = \sum_r t^{r-1}$; hence $c(x) = x^{|A|-1}\,AA_{1/x}$ for nonempty $A$. For $A = aab$, $AA = 100$, $AA_t = t^2$ and $c(x) = 1$.

## Sources

- A. M. Odlyzko, "Enumeration of strings", in *Combinatorial Algorithms on Words* (A. Apostolico and Z. Galil, eds.), NATO ASI Series F12, Springer, 1985, 205–228, Section 3 (correlations of strings), <https://www.dtc.umn.edu/~odlyzko/doc/arch/string.enumerate.pdf>.
