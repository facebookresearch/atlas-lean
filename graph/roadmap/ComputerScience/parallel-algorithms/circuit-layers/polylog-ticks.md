# Polynomial size and polylogarithmic depth give polylogarithmic charged time

Let $B=1+\lceil\log_2(n+2)\rceil$ for an input length $n$. If the number $P$ of installed
processors is at most $(n+2)^a$ and the directory has at most $B^d$ rounds, its tick budget is
at most $(a+2)B^{d+1}$. The delivery latency in this clock is $\lceil\log_2 P\rceil$; producing
the directory is a separate setup cost, not a per-input computation.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §6.5.1, Theorem 6.24 and its proof, p. 110, <https://theory.cs.princeton.edu/complexity/book.pdf>. The text relates NC to efficient parallel computation by assigning processors to circuit nodes and unrolling parallel time into layers. The explicit $(a+2)B^{d+1}$ bound with $B=1+\lceil\log_2(n+2)\rceil$ is proved here, not asserted by the book.
