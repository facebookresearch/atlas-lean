# Charging probability of a winnowing window

Let $w \ge 1$ and let $i$ be a window of [winnowing](winnow.md) with $1 \le i$ and $i + w \le n$, so that it is not the first
window. Among all $n!$ permutations $\sigma$ of the $n$ positions, used as the hash sequence, exactly the fraction
$2/(w + 1)$ make window $i$ [charged](charged.md), that is, make it select a position that no window to its left selects:

$$\#\{\sigma : \text{window } i \text{ is charged}\} \cdot (w + 1) = 2 \cdot n!.$$

## Sources

- S. Schleimer, D. S. Wilkerson and A. Aiken, "Winnowing: local algorithms for document fingerprinting", in *Proc. 2003 ACM SIGMOD International Conference on Management of Data*, 2003, 76–85, <https://doi.org/10.1145/872757.872770>, read in the authors' copy <https://theory.stanford.edu/~aiken/publications/papers/sigmod03.pdf>: Sec. 3.1 (the charge function, the three cases for the minimum of the union of two consecutive windows, and "the
  expected value of $X_i$ is $2/(w + 1)$"), p. 80.
