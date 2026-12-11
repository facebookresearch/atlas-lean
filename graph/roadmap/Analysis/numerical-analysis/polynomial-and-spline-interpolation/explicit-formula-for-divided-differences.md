# Explicit formula for divided differences

For distinct real numbers $x_0, \dots, x_n$ and a real function $f$ defined at them, the [divided difference](divided-differences.md) is

$$f[x_0, \dots, x_n] = \sum_{j=0}^{n} \frac{f(x_j)}{\prod_{k \ne j} (x_j - x_k)}.$$

## Remarks

The source's claims beyond the statement above.

- "One important property of any divided difference is that it is a symmetric function of its arguments. This means that if we assume that $y_0, \dots, y_n$ is any permutation of $x_0, \dots, x_n$, then $f[y_0, \dots, y_n] = f[x_0, \dots, x_n]$." (Levy, Section 3.6, p. 30)
- "Since the order of the points does not change the value of the divided difference, we can assume, without any loss of generality, that $x_0 < x_1$." (Levy, Section 3.7, p. 32)

## Sources

- D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of Mathematics, University of Maryland, version of 4 January 2021, Section 3.5, item 3 and formula (3.22), and the remark in Section 3.7 that the order of the points does not change the divided difference. <https://www.math.umd.edu/~dlevy/resources/notes.pdf>
