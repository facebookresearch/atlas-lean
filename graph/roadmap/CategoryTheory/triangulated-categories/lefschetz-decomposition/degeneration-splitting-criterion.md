# Splitting criterion from degenerate spectral sequences

Let $\mathcal A$ be an abelian category, let $D^b(\mathcal A)$ be its bounded derived category,
the full subcategory of the derived category formed by the bounded complexes, and let $X$ be an
object of $D^b(\mathcal A)$ with cohomology objects $H^i(X)$. The following two conditions are
equivalent:

1. for every cohomological functor $T$ from $D^b(\mathcal A)$ to an abelian category,
   [Verdier's spectral sequence](verdier-spectral-sequence.md)
   $E_2^{pq} = T(H^q(X)[p]) \Rightarrow T(X[p+q])$ degenerates: all its differentials $d_r$ with
   $r \ge 2$ vanish;
2. $X$ is isomorphic in $D^b(\mathcal A)$ to $\bigoplus_i H^i(X)[-i]$, a finite direct sum since
   $H^i(X) = 0$ for all but finitely many $i$.

## Depends on

- [Verdier's spectral sequence of a cohomological functor](verdier-spectral-sequence.md), for the
  spectral sequence in condition 1
- [The derived category of an abelian category](../../homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md),
  for $D^b(\mathcal A)$, a full subcategory of the derived category

## Sources

- P. Deligne, *Théorème de Lefschetz et critères de dégénérescence de suites spectrales*,
  Publ. Math. IHÉS 35 (1968), 107–126, <https://doi.org/10.1007/BF02698925>: Proposition (1.2),
  p. 107, with its proof, pp. 107–108; degeneration read as the vanishing of the differentials
  $d_r$, $r \ge 2$, as in the proof of Théorème (1.5), p. 109.
