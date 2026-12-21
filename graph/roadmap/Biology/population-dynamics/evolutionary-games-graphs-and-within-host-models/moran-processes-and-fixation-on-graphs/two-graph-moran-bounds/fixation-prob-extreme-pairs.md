# Exponentially small and nearly certain fixation

For every constant mutant fitness
$r > 0$, with $n + 1$ vertices:
1. residents on the clique and mutants on the star (`cliqueWeights`, `starWeights`) give a
   fixation probability of a single mutant smaller than any exponentially small quantity: for
   every $a > 1$, $a^{n+1} f(K_{n+1}, S_{n+1}; r) \to 0$ as $n \to \infty$;
2. residents on the star and mutants on the clique give a fixation probability at least
   $1 - C/(n+1)$ for a constant $C$ and all large $n$.

The two readings with explicit quantifiers are derived here.

Source's version: Melissourgos, Nikoletseas, Raptopoulos and Spirakis state that there is a pair
of graphs whose fixation probability is $o(a^{-n})$ for constant $a > 1$ and constant $r$, and a
pair of families of graphs whose fixation probability is at least $1 - O(1/n)$ for constant
$r > 0$ (Theorem 15), from their Theorems 11 and 14.

## Sources

- T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022) 77–96, numbering of arXiv:1710.07365v3 (the version read), Section 6, Theorem 15.
