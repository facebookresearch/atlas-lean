# Vertical decompositions have complexity n to the 2d minus 4

For all integers $d \ge 4$ and $s \ge 1$ and every $\varepsilon > 0$ there is a constant $c$, depending on $d$, $s$ and $\varepsilon$, such that

$$\mathrm{VD}_{d,s}(n) \le c\, n^{2d - 4 + \varepsilon} \quad \text{for all } n \ge 1,$$

where $\mathrm{VD}_{d,s}(n)$ is the largest complexity of the [vertical decomposition](vertical-decomposition-of-an-arrangement-of-surfaces.md) of an arrangement of $n$ surface patches in $\mathbb{R}^d$ of complexity at most $s$ (Koltun). In dimension four this is the bound $O(n^{4+\varepsilon})$.

## Depends on

- [Vertical decomposition of an arrangement of surfaces](vertical-decomposition-of-an-arrangement-of-surfaces.md)

## Proof depends on

The source's proof counts the visibility events of the four-dimensional construction (Koltun, Sections 2 and 3) and then runs the induction on the dimension of Chazelle, Edelsbrunner, Guibas and Sharir from dimension four (Section 4); no page of the graph states these steps yet.

## Remarks

The source's claims beyond the statement above. Koltun writes that "The complexity of the vertical decomposition of an arrangement of $n$ fixed-degree algebraic surfaces in $\mathbb{R}^d$, for $d \ge 3$, is known to be $O(n^{2d-3} \beta(n))$", where "$\beta(n)$ is an extremely slow-growing function of $n$ (which also depends on $d$ and on the maximum degree of the polynomials that define the surfaces)", and that "In dimensions $d > 3$, the only known lower bound is the trivial $\Omega(n^d)$" (Section 1). His construction in Section 2 takes each patch to be part of the graph of a function and notes that "any semi-algebraic surface of constant description complexity can be split into a constant number of algebraic surfaces as above; our analysis thus extends trivially to such semi-algebraic surfaces". His analysis assumes "that the surfaces in $\Gamma$ are in general position", which "incurs no real loss of generality" (Section 2).

## Sources

- V. Koltun, "Almost tight upper bounds for vertical decompositions in four dimensions", *Journal of the ACM* 51 (2004), 699–730, doi:[10.1145/1017460.1017461](https://doi.org/10.1145/1017460.1017461); preliminary version in *Proceedings of the 42nd IEEE Symposium on Foundations of Computer Science* (2001), 56–65: Theorem 3.1 (dimension four), Theorem 4.1 (every dimension $d \ge 4$: "The number of cells in the vertical decomposition of an arrangement of $n$ fixed-degree algebraic surfaces or surface patches in dimension $d$, for $d \ge 4$, is $O(n^{2d-4+\varepsilon})$"), and footnotes 1 and 2 (the constants depend on $d$, on the maximum degree and on $\varepsilon$).
- P. K. Agarwal and M. Sharir, "Arrangements and their applications", in *Handbook of Computational Geometry*, J.-R. Sack and J. Urrutia (eds.), North-Holland, 2000, 49–119, doi:[10.1016/B978-044482537-7/50003-6](https://doi.org/10.1016/B978-044482537-7/50003-6): Section 10.2 (Theorem 10.1, the earlier bound of Chazelle et al. for the vertical decomposition of $n$ surface patches satisfying (A1) and (A2)).
- D. Halperin and M. Sharir, "Arrangements", Chapter 28 of *Handbook of Discrete and Computational Geometry*, 3rd ed., J. E. Goodman, J. O'Rourke and C. D. Tóth (eds.), CRC Press, 2017; preliminary version at <http://www.csun.edu/~ctoth/Handbook/chap28.pdf>: Table 28.3.1 (surfaces in $\mathbb{R}^d$, $d \ge 4$: $O(n^{2d-4+\epsilon})$).
