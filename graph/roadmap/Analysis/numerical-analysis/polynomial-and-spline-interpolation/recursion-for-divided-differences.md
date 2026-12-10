# Recursion for divided differences

For distinct real numbers $x_0, \dots, x_n$, $n \ge 1$, and a real function $f$ defined at them, the [divided differences](divided-differences.md) satisfy

$$f[x_0, \dots, x_n] = \frac{f[x_1, \dots, x_n] - f[x_0, \dots, x_{n-1}]}{x_n - x_0}.$$

## Remarks

The source's claims beyond the statement above. In the proof of Lemma 3.7, with $Q_k(x)$ "a polynomial of degree $\le k$, that interpolates $f(x)$ at $x_0, \dots, x_k$", Levy writes: "We now consider the unique polynomial $P(x)$ of degree $\le n - 1$ that interpolates $f(x)$ at $x_1, \dots, x_n$, and claim that $Q_n(x) = P(x) + \frac{x - x_n}{x_n - x_0}[P(x) - Q_{n-1}(x)]$" (D. Levy, *Introduction to Numerical Analysis*, Section 3.6, proof of Lemma 3.7, eq. (3.26)).

## Expansion

Statement prerequisites:

- [Divided differences](divided-differences.md)

## Related topics

- [Divided Difference Table](divided-difference-table.md)

## Sources

- D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of Mathematics, University of Maryland, version of 4 January 2021, Section 3.6, Lemma 3.7 and its proof. <https://www.math.umd.edu/~dlevy/resources/notes.pdf>
