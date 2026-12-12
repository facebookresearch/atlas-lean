# Complexity of the planar Euclidean maximum TSP

What is the computational complexity of finding a [tour of greatest Euclidean length](maximum-euclidean-traveling-salesman-tour.md) through $n$ given points of the plane? In particular, is the problem NP-hard, or solvable in polynomial time?

## Depends on

- [Maximum Euclidean traveling salesman tour](maximum-euclidean-traveling-salesman-tour.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed asks: "What is the complexity of finding a tour of maximum Euclidean length for a planar point set?" (TOPP, Statement), and it is "Open." (Status/Conjectures). "The problem is not even known to be in NP. A polynomial algorithm would require some understanding of problem 33 (sum of square roots), at least for classes of instances arising from the computation of tour length." (Related Open Problems). Barvinok, Fekete, Johnson, Tamir, Woeginger and Woodroofe show that the maximum TSP is solvable in polynomial time for any fixed dimension and any polyhedral norm, and "Theorem 4 Maximum TSP under Euclidean distances in Rd is an NP-hard problem if d ≥ 3."; they write that "the complexity of the Maximum TSP in R2 under the Euclidean metric remains an open question" (Section 1), and they state "Conjecture 30 The Maximum TSP for Euclidean distances in the plane is an NP-hard problem." (Section 6).

## Sources

- [The Open Problems Project, problem 49](https://topp.openproblem.net/p49), source file `Problems/P.000049` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures, and Related Open Problems.
- A. Barvinok, S. P. Fekete, D. S. Johnson, A. Tamir, G. J. Woeginger and R. Woodroofe, "The geometric maximum traveling salesman problem", *Journal of the ACM* 50 (2003), 641–664, doi:[10.1145/876638.876640](https://doi.org/10.1145/876638.876640); author copy arXiv:cs/0204024v2: Section 1, Theorem 4, and Conjecture 30 in Section 6.
