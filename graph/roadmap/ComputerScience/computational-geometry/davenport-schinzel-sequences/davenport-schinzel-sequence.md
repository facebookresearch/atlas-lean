# Davenport–Schinzel sequence

Let $n, s \ge 1$. An *$(n, s)$-Davenport–Schinzel sequence* is a finite sequence over an alphabet $A$ of $n$ symbols in which no two consecutive symbols are equal and which contains no alternating subsequence $\dots a \dots b \dots a \dots b \dots$ of length $s + 2$ for any two distinct symbols $a, b \in A$. Not every symbol of $A$ has to appear, and the empty sequence and every sequence of length one qualify. Write $\lambda_s(n)$ for the largest length of an $(n, s)$-Davenport–Schinzel sequence, which is [attained](is-greatest-extremal-length.md). For example, $abcbacb$ is a $(3, 4)$- but not a $(3, 3)$-Davenport–Schinzel sequence, since it contains $bcbcb$.

## Sources

- D. Halperin and M. Sharir, "Arrangements", Chapter 28 of *Handbook of Discrete and Computational Geometry*, 3rd ed., J. E. Goodman, J. O'Rourke and C. D. Tóth (eds.), CRC Press, 2017, <https://doi.org/10.1201/9781315119601>: Section 28.10, the definition of an $(n, s)$ Davenport–Schinzel sequence and of $\lambda_s(n)$
- *Computational Geometry*, lecture notes, ETH Zürich, autumn 2013, Chapter 12 (Davenport–Schinzel sequences), <https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%2012.pdf>: Definition 12.1
