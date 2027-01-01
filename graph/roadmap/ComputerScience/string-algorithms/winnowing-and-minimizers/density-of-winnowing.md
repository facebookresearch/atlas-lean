# Density of winnowing

Let $w \ge 1$. The expected fraction of the $n$ positions that [winnowing](winnow.md) with windows of size $w$ selects, for a
uniformly random permutation of the $n$ positions used as the hash sequence, tends to

$$\frac{2}{w + 1} \qquad (n \to \infty).$$

## Remarks

The source's claims beyond the statement above. Schleimer, Wilkerson and Aiken state this density for random hashes from a
range so large that ties for the minimum of a small window can be ignored (Sec. 3.1, p. 80); a random permutation has no
ties. For hashes from a finite range see
[density of winnowing with ties in a finite hash range](density-of-winnowing-with-ties-in-a-finite-hash-range.md).

## Sources

- S. Schleimer, D. S. Wilkerson and A. Aiken, "Winnowing: local algorithms for document fingerprinting", in *Proc. 2003 ACM SIGMOD International Conference on Management of Data*, 2003, 76–85, <https://doi.org/10.1145/872757.872770>, read in the authors' copy <https://theory.stanford.edu/~aiken/publications/papers/sigmod03.pdf>: Definition 1 (winnowing), p. 79, and Sec. 3.1, pp. 79–80.
