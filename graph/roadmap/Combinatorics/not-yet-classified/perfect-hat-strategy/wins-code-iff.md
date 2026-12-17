# Perfect-code losses are precisely the codewords

Suppose $C$ is a set of $n$-bit assignments with a unique codeword at distance at most one
from every assignment. Each player guesses the color giving an assignment outside $C$ if
exactly one of their two completions lies in $C$; otherwise they abstain. The team makes at
least one guess and no wrong guesses on $x$ exactly when $x\notin C$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.9, Exercise 1.18(4), p. 26, asks for an attaining graph at Hamming lengths. Here the exact loss set is proved to be the supplied radius-one perfect code for the particular guessing rule.
