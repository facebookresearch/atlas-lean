# Explicit formula for divided differences

For distinct real numbers $x_0, \dots, x_n$ and a real function $f$ defined at them, the [divided difference](divided-differences.md) is

$$f[x_0, \dots, x_n] = \sum_{j=0}^{n} \frac{f(x_j)}{\prod_{k \ne j} (x_j - x_k)}.$$

## Remarks

The source's claims beyond the statement above.

- Levy states that every divided difference is a symmetric function of its arguments: permuting the points $x_0, \dots, x_n$ leaves $f[x_0, \dots, x_n]$ unchanged (Levy, Section 3.6, p. 30).
- For $n \ge 1$, Levy uses this symmetry to label two nodes in increasing order (Levy, Section 3.7, p. 32).

## Sources

- D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of Mathematics, University of Maryland, version of 4 January 2021, Section 3.5, item 3 and formula (3.22); Section 3.6, p. 30; Section 3.7, p. 32. <https://www.math.umd.edu/~dlevy/resources/notes.pdf>
