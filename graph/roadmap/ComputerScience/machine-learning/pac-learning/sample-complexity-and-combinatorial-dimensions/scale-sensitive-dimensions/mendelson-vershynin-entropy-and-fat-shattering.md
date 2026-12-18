# Mendelson–Vershynin bound on covering numbers by fat-shattering dimension

Mendelson and Vershynin bounded the L2 covering numbers of a class of bounded real functions by its fat-shattering dimension at a proportional scale, extending Haussler's bound from Boolean classes with optimal dependence.

**Theorem (Mendelson–Vershynin, 2003).** There are absolute constants $C, c > 0$ such that for every set $\Omega$, every class $F$ of functions $f : \Omega \to [-1, 1]$, every probability measure $\mu$ on $\Omega$ for which the $L_2(\mu)$ distance is defined on $F$, and every $0 < t < 1$,

$$
N\bigl(F, t, L_2(\mu)\bigr) \le \left(\frac{2}{t}\right)^{C \cdot \mathrm{fat}_{c t}(F)},
$$

where $N(F, t, L_2(\mu))$ is the minimal number of $L_2(\mu)$-balls of radius $t$ covering $F$ and $\mathrm{fat}_{ct}(F)$ is the fat-shattering dimension of $F$ at scale $ct$, assumed finite.

## Expansion

Discretize: it suffices to bound covering numbers with respect to empirical measures on finitely many points, so $F$ is a set of vectors in $[-1,1]^n$ with the normalized Euclidean norm. Mendelson and Vershynin take a maximal $t$-separated subset and use a probabilistic extraction argument: restricting to a random subset of coordinates of suitable size preserves separation in $\ell_\infty$ at a scale proportional to $t$, and a large $\ell_\infty$-separated set of vectors forces a large set that is $ct$-shattered, by a combinatorial lemma on cubes in $\ell_\infty^n$ analogous to the Sauer–Shelah lemma.

Key unstated prerequisites needed before this node is ready for formalization:

- Haussler's packing bound for Boolean classes of bounded VC dimension, which this result extends.
- Covering numbers with respect to empirical $L_2$ norms and their relation to $\ell_\infty$ separation on random coordinate subsets.

## Depends on

- [Dudley's entropy integral bound for empirical Rademacher complexity](../../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/dudley-entropy-integral-for-rademacher-complexity.md)

## Proof depends on

- [Dudley's entropy integral bound for empirical Rademacher complexity](../../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/dudley-entropy-integral-for-rademacher-complexity.md)
- [Haussler's sphere-packing bound for classes of bounded VC dimension](../packing-and-one-inclusion-graphs/haussler-sphere-packing-bound.md)

## Sources

- S. Mendelson and R. Vershynin, "Entropy and the combinatorial dimension", Inventiones Mathematicae 152(1) (2003), 37–55, [doi:10.1007/s00222-002-0266-3](https://doi.org/10.1007/s00222-002-0266-3) (main theorem, stated in the abstract and introduction).
