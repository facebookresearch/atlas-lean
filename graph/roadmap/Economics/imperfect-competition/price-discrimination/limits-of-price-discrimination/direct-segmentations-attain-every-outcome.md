# Direct segmentations attain every outcome

Take a [monopoly market with finitely many values](segmentations-of-a-market-with-finitely-many-values.md) with aggregate market $x^*$ and the sets $X_k$ of markets for which $v_k$ is optimal.

1. If $v_k$ is optimal for each of finitely many markets, it is optimal for every convex combination of them.
2. A *direct segmentation* of $x^*$ is a segmentation with at most one segment $x_k \in X_k$ for each price $v_k$,
   priced at $v_k$. For every segmentation $\sigma$ of $x^*$ with an optimal pricing strategy $\phi$ there is a direct
   segmentation with the same joint distribution of values and prices: the mass of consumers with value $v_j$
   charged $v_k$ is $\sum_{x} \sigma(x) \phi_k(x) x_j$ in both. In particular it has the same consumer surplus,
   producer surplus and output.

## Proof

Part 1 holds because $X_k$ is cut out of the simplex by the linear inequalities $R_k \ge R_i$. For part 2, for each
$k$ with $\tau_k = \sum_x \sigma(x) \phi_k(x) > 0$, let the segment priced at $v_k$ be
$x_k = \tau_k^{-1} \sum_x \sigma(x) \phi_k(x)\, x$ with weight $\tau_k$. It is a convex combination of the markets $x$
with $\phi_k(x) > 0$, all in $X_k$ because $\phi$ is optimal, so $x_k \in X_k$ by part 1. The weights $\tau_k$ sum to
$1$ and $\sum_k \tau_k x_k = \sum_x \sigma(x) x = x^*$. In the segment $x_k$, the mass of value $v_j$ charged $v_k$ is
$\tau_k (x_k)_j = \sum_x \sigma(x) \phi_k(x) x_j$. Consumer surplus, producer surplus and output are sums over these
masses, so they agree.

## Depends on

- [Segmentations of a monopoly market with finitely many values](segmentations-of-a-market-with-finitely-many-values.md)

## Proof depends on

None.

## Sources

- D. Bergemann, B. Brooks and S. Morris, "The limits of price discrimination", *American Economic Review*
  105(3):921–957, 2015, <https://doi.org/10.1257/aer.20130848>. Read in the published article; section, result and
  equation numbering and page numbers are the article's. Section IIA, the convexity of $X_k$ in the proof of Lemma 1, p. 933; Section IIC, the merged market, p. 939, the
  definition of a direct segmentation with the direct pricing rule, p. 940, and Proposition 2 (Extremal and Direct
  Segmentation), part (ii), with the construction of $\sigma''$ and $x^k$ in its proof, p. 941. The article also
  proves part (i), for extremal segmentations; this page does not.
