# Density of winnowing with ties in a finite hash range

This node covers the density of [winnowing](winnow.md), with rightmost tie-breaking, for hashes independent and uniformly
distributed on a finite linearly ordered set, where ties have positive probability. The density of winnowing is
$2/(w + 1)$ in the tie-free model ([density of winnowing](density-of-winnowing.md)); ties can change the density for $w \ge 2$.
For example, with $w = 2$ and independent fair binary hashes, rightmost tie-breaking selects a new position in $6$ of the $8$
equally likely triples, so the limiting density is $3/4$ rather than $2/3$.

## Depends on

- [Winnowing](winnow.md)
- [Density of winnowing](density-of-winnowing.md)

## Expansion

State, with a source that settles it, the exact limiting density of winnowing with rightmost tie-breaking for hashes
independent and uniform on a finite range of size $r$, and its convergence to $2/(w + 1)$ as $r \to \infty$. Schleimer,
Wilkerson and Aiken assume the range is large enough to ignore ties (Sec. 3.1) and examine the assumption only empirically
(Sec. 5).

## Sources

- S. Schleimer, D. S. Wilkerson and A. Aiken, "Winnowing: local algorithms for document fingerprinting", in *Proc. 2003 ACM SIGMOD International Conference on Management of Data*, 2003, 76–85, <https://doi.org/10.1145/872757.872770>, read in the authors' copy <https://theory.stanford.edu/~aiken/publications/papers/sigmod03.pdf>: Sec. 3.1, p. 80 (ties neglected), and Sec. 5.
