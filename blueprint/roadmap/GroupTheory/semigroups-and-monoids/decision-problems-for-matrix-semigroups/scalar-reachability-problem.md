# Scalar reachability problem for matrix semigroups

The scalar reachability problem asks, given finitely many square matrices, two vectors and a scalar, whether some nonempty product of the matrices, read through the two vectors, gives that scalar.

**Scalar reachability.** Input: $n \times n$ integer matrices $M_1, \dots, M_k$, vectors $u, v \in \mathbb{Z}^n$ and $a \in \mathbb{Z}$. Question: is there $N \in \langle M_1, \dots, M_k \rangle$ with $v N u^{\mathsf{T}} = a$?

## Remarks

The source's claims beyond the statement above. Halava, Harju and Hirvensalo, in the paragraph immediately before Theorem 9, specialise the problem with $u = v = (1, 0, \dots, 0)$ and $a = 0$ to the question whether some product has upper left entry $0$, the zero-in-the-upper-left-corner problem.

## Sources

- V. Halava, T. Harju and M. Hirvensalo, "Undecidability bounds for integer matrices using Claus instances", *International Journal of Foundations of Computer Science* 18(5):931–948, 2007, doi:10.1142/S0129054107005066; read in the authors' open-access copy at <https://users.utu.fi/harju/articles/HHH_ClausInst.pdf>: Section 1, Problem 5, and the paragraph immediately before Theorem 9 in Section 3 (author copy numbering).
