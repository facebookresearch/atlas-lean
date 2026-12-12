# Mendelson-Vershynin bound of entropy by combinatorial dimension

The $L_2(\mu)$ metric entropy of a uniformly bounded class at scale $t$ is at most a constant times its fat-shattering dimension at scale $ct$ times $\log(2/t)$, uniformly over all probability measures.

Let $F$ be a class of measurable functions on a probability space $(\Omega, \mu)$ with $|f| \le 1$ for all $f \in F$, and let $\operatorname{fat}_F(\cdot)$ be its fat-shattering dimension. Let $N(F, t, L_2(\mu))$ denote the minimal number of $L_2(\mu)$ balls of radius $t$ covering $F$.

**Theorem (Mendelson-Vershynin).** There are absolute constants $c, C > 0$ such that for every probability measure $\mu$ and every $0 < t < 1$,

$$
\log N\big(F, t, L_2(\mu)\big) \le C\, \operatorname{fat}_F(ct)\, \log\frac{2}{t}.
$$

In particular the bound is independent of the cardinality of the support of $\mu$, so it applies to empirical measures on any number of points and yields uniform entropy bounds and Dudley entropy integrals depending only on the combinatorial dimension.

## Expansion

The proof reduces to a finite $\mu$ by approximation, discretizes $F$ to a class of $\{0, \dots, p\}$-valued functions at resolution comparable to $t$, and proves a probabilistic extraction lemma: a large $t$-separated set in $L_2(\mu)$ contains, on a random subset of coordinates of controlled size, many functions that are separated coordinatewise, to which a combinatorial Sauer-type bound for multivalued classes applies. The removal of the logarithmic dependence on the sample size is the key improvement over the earlier bound of Alon et al. A good expansion adds pages for the multivalued Sauer-Shelah lemma and the coordinate-extraction lemma.

## Depends on

- [Fat-shattering dimension characterizes distribution-free uniform convergence of real-valued classes](fat-shattering-characterizes-uniform-glivenko-cantelli.md)
- [Empirical Covering Number](../../../generalization-bounds-and-concentration/rademacher-complexity/empirical-covering-number.md)

## Proof depends on

- [Fat-shattering dimension characterizes distribution-free uniform convergence of real-valued classes](fat-shattering-characterizes-uniform-glivenko-cantelli.md)
- [Sauer bound for the growth function](../../sample-complexity-and-combinatorial-dimensions/growth-function-and-sauer-closed-form/growth-function-le-sum.md)

## Sources

- Shahar Mendelson, Roman Vershynin, *Entropy and the combinatorial dimension*, Inventiones Mathematicae 152(1) (2003), Theorem 1 (main entropy bound), Section 1. <https://doi.org/10.1007/s00222-002-0266-3>
