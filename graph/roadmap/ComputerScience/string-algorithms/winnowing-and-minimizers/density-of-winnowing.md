# Density of winnowing

Let $w \ge 1$. The expected fraction of the $n$ positions that [winnowing](winnow.md) with windows of size $w$ selects, for a
uniformly random permutation of the $n$ positions used as the hash sequence, tends to

$$\frac{2}{w + 1} \qquad (n \to \infty).$$

A uniformly random permutation models independent, identically distributed hashes without ties.

## Remarks

The source's claims beyond the statement above. Schleimer, Wilkerson and Aiken state the density for random hashes,
assuming "that the space of hash values is very large so that we can safely ignore the possibility that there is a tie for
the minimum value for any small window size" (Sec. 3.1, p. 80), and conclude "Thus the density is $d = 2/(w + 1)$" (Sec. 3.1,
p. 80).

## Sources

- S. Schleimer, D. S. Wilkerson and A. Aiken, "Winnowing: local algorithms for document fingerprinting", in *Proc. 2003 ACM SIGMOD International Conference on Management of Data*, 2003, 76–85, <https://doi.org/10.1145/872757.872770>, read in the authors' copy <https://theory.stanford.edu/~aiken/publications/papers/sigmod03.pdf>: Definition 1 (winnowing), p. 79, and Sec. 3.1, pp. 79–80.
