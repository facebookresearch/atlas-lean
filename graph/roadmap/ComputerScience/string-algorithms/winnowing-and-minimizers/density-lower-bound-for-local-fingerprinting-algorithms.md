# Density lower bound for local fingerprinting algorithms

Let $H$ be a finite nonempty linearly ordered set of hash values, let $w \ge 1$, and let $F$ be a
[local algorithm](is-local.md) with selection function $S$. For hashes independent and uniformly distributed on $H$, ties
allowed, the density of $F$ is at least $1.5/(w + 1)$: for every $\varepsilon > 0$ and all sufficiently large $n$,

$$\frac{\mathbb E[\#F(h)]}{n} \ge \frac{1.5}{w + 1} - \varepsilon,$$

where $h$ is uniform on the sequences of $n$ hashes and $\#F(h)$ is the number of positions $F$ selects.

## Remarks

The source's claims beyond the statement above. Schleimer, Wilkerson and Aiken note that "winnowing algorithm, with a density
of $2/(w + 1)$, is within 33% of this lower bound" (Sec. 4, after Theorem 1, p. 81); their Observation 1 reads: "This result can be improved
slightly: … Apply the Cauchy-Schwartz inequality to show $\Delta \ge 1/w$. The proof above then gives density
$d \ge (1.5 + \frac{1}{2w})/(w + 1)$" (p. 81); and they write: "We conjecture therefore that
$2/(w + 1)$ is a lower bound on the density of any local fingerprinting algorithm" (p. 81).

## Sources

- S. Schleimer, D. S. Wilkerson and A. Aiken, "Winnowing: local algorithms for document fingerprinting", in *Proc. 2003 ACM SIGMOD International Conference on Management of Data*, 2003, 76–85, <https://doi.org/10.1145/872757.872770>, read in the authors' copy <https://theory.stanford.edu/~aiken/publications/papers/sigmod03.pdf>: Definition 2 (local algorithms) and Theorem 1 with its proof, p. 81.
