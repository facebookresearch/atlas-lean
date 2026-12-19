# The pallet loading problem

An instance of the *pallet loading problem* is a tuple $(A, B, a, b, n)$ of positive integers; the source speaks of "numbers", and this page takes them to be positive integers. It is a *yes-instance* when there are $n$ closed rectangles in the plane, each a translate of $[0, a] \times [0, b]$ or of $[0, b] \times [0, a]$, with pairwise disjoint interiors, all contained in $[0, A] \times [0, B]$. The positions of the rectangles are arbitrary real translations, and either axis-parallel orientation may be chosen for each rectangle separately.

The instance is encoded as a bitstring by writing each of the five numbers in binary, writing each binary digit $0$ as $00$ and $1$ as $11$, and ending each number with $01$. The encoded *input length* is therefore $2(\beta(A) + \beta(B) + \beta(a) + \beta(b) + \beta(n)) + 10$, where $\beta(m)$ is the number of binary digits of $m$, so it is within constant factors of $1 + \log_2 A + \log_2 B + \log_2 a + \log_2 b + \log_2 n$, and it can be exponentially smaller than $n$. As a [decision problem](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md), pallet loading is true exactly on the encodings of yes-instances.

## Depends on

- [Decision problems](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md)

## Sources

- [The Open Problems Project, problem 55](https://topp.openproblem.net/p55), source file `Problems/P.000055` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement ("Given two pairs of numbers, $(A,B)$ and $(a,b)$, and a number $n$, decide whether $n$ small rectangles of size $a \times b$, in either axis-parallel orientation, can be packed into a large rectangle of size $A \times B$") and Motivation ("first-rate example of the relevance of coding input and output").
