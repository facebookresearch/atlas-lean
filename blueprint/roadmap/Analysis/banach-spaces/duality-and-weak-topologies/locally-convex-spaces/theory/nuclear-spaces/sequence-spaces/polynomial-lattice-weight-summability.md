# Polynomial decay is summable on an integer lattice

For d≥1 and s>d, $sum_{k∈Z^d}(1+|k_1|+...+|k_d|)^{-s}<infinity$. The same holds for N^d.

## Proof sketch

Bound the summand by $product_j(1+|k_j|)^{-s/d}$ and sum the nonnegative product. Each one-dimensional factor converges by the p-series theorem, since s/d>1. Restriction gives the nonnegative lattice result.

## Depends on

## Proof depends on

- [Convergence of the shifted p-series](../../../../../../sequences-and-series/p-series-convergence.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/PSeries.lean), p-series convergence via summable_one_div_rpow and Cauchy condensation.
- Alexandre Grothendieck, Produits tensoriels topologiques et espaces nucléaires, Memoirs of the American Mathematical Society16 (1955), fourth printing1966 — [source edition](https://webusers.imj-prg.fr/~leila.schneps/grothendieckcircle/PTT.pdf), ChapterII §2.3,pp.54–55, rapid multi-index weights.
