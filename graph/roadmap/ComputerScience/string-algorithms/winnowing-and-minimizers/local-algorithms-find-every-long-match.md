# Local algorithms find every long match

Let $k \ge 1$ and $w \ge 1$, let $t = w + k - 1$ be the guarantee threshold, let $g$ hash $k$-grams, and let $F$ be a
[local algorithm](is-local.md) with selection function $S$, run on the [hashes of the $k$-grams](kgram-hashes.md) of a
document. If two documents $u$ and $v$ share a substring of length $L \ge t$, starting at position $p$ in $u$ and at
position $q$ in $v$ (with $p + L \le |u|$ and $q + L \le |v|$), then there is a $j$ with $j + k \le L$ such that $F$ selects
position $p + j$ of the $k$-gram hashes of $u$ and position $q + j$ of those of $v$, so that both are hashes of the same
$k$-gram of the shared substring.

## Sources

- S. Schleimer, D. S. Wilkerson and A. Aiken, "Winnowing: local algorithms for document fingerprinting", in *Proc. 2003 ACM SIGMOD International Conference on Management of Data*, 2003, 76–85, <https://doi.org/10.1145/872757.872770>, read in the authors' copy <https://theory.stanford.edu/~aiken/publications/papers/sigmod03.pdf>: Sec. 4, Lemma 1 (correctness of local algorithms) and its proof, p. 81.
