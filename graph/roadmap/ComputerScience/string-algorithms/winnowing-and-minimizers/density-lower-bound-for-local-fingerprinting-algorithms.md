# Density lower bound for local fingerprinting algorithms

Let $H$ be a finite nonempty linearly ordered set of hash values, let $w \ge 1$, and let $F$ be a
[local algorithm](is-local.md) with selection function $S$. For hashes independent and uniformly distributed on $H$, ties
allowed, the density of $F$ is at least $1.5/(w + 1)$: for every $\varepsilon > 0$ and all sufficiently large $n$,

$$\frac{\mathbb E[\#F(h)]}{n} \ge \frac{1.5}{w + 1} - \varepsilon,$$

where $h$ is uniform on the sequences of $n$ hashes and $\#F(h)$ is the number of positions $F$ selects. The same lower bound
holds for independent hashes uniform on $[0, 1]$ and measurable local rules: the offsets chosen in disjoint windows are still
independent with the same distribution.

## Remarks

The source's claims beyond the statement above. Without ties, the density $2/(w + 1)$ of
[winnowing](density-of-winnowing.md) is exactly $4/3$ of the basic lower bound $1.5/(w + 1)$; the authors describe it as
within $33\%$ of that bound (Sec. 4, after Theorem 1, p. 81). The bound can be improved slightly (Observation 1, p. 81). Let
$\Delta$ be the probability that $S$ selects the same offset in two disjoint windows. The argument for Theorem 1 gives density
at least $(1.5 + \Delta/2)/(w + 1)$, and $\Delta \ge 1/w$ by the Cauchy–Schwarz inequality, so that for every $\varepsilon > 0$
and all sufficiently large $n$

$$\frac{\mathbb E[\#F(h)]}{n} \ge \frac{1.5 + \frac{1}{2w}}{w + 1} - \varepsilon.$$

The authors conjecture that $2/(w + 1)$ is a lower bound for the density of every local algorithm (p. 81).

## Sources

- S. Schleimer, D. S. Wilkerson and A. Aiken, "Winnowing: local algorithms for document fingerprinting", in *Proc. 2003 ACM SIGMOD International Conference on Management of Data*, 2003, 76–85, <https://doi.org/10.1145/872757.872770>, read in the authors' copy <https://theory.stanford.edu/~aiken/publications/papers/sigmod03.pdf>: Definition 2 (local algorithms) and Theorem 1 with its proof, p. 81.
