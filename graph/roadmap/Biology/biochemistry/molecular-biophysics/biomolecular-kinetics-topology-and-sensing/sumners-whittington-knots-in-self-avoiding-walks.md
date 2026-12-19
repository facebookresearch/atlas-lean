# Sumners-Whittington theorem: all but exponentially few long self-avoiding polygons in Z^3 are knotted

Almost all long self-avoiding polygons on the cubic lattice are knotted: unknotted polygons grow at a strictly smaller exponential rate, proving the Frisch-Wasserman-Delbruck conjecture that long ring polymers are knotted.

Let $p_n$ be the number of $n$-step self-avoiding polygons in $\mathbb Z^3$, up to translation, and $p_n^{0}$ the number whose underlying closed curve is unknotted; both vanish for odd $n$, and $p_n>0$ for even $n\ge4$. Let $\kappa=\lim n^{-1}\log p_n$ be the connective constant for polygons, the limit taken along even $n\to\infty$ and existing by supermultiplicativity.

**Theorem (Sumners and Whittington, 1988).** Under the hypotheses above, the limit $\kappa_0=\lim n^{-1}\log p_n^{0}$ along even $n\to\infty$ exists and is strictly smaller than $\kappa$, so the probability that a uniformly random $n$-step polygon is unknotted decays exponentially along even $n$:

$$
\kappa_0<\kappa,\qquad \frac{p_n^{0}}{p_n}=e^{-(\kappa-\kappa_0)n+o(n)}\to0\quad(n\to\infty,\ n\ \text{even}).
$$

The proof inserts a small knotted ball into polygons using Kesten's pattern theorem, which shows that all but exponentially few polygons contain the pattern, and uses that a connected sum with a nontrivial knot cannot be unknotted.

## Depends on

- [Smooth ambient isotopy of Euclidean 3-space](../../../../Topology/knot-theory/knots-links-and-ambient-isotopy/ambient-isotopy.md)

## Proof depends on

- [Fekete's lemma with a general normalization](../../../../StatisticalMechanics/random-cluster-model/free-energy-of-the-random-cluster-model/fkl-tendsto-div-of-subadditive.md)
- [Smooth ambient isotopy of Euclidean 3-space](../../../../Topology/knot-theory/knots-links-and-ambient-isotopy/ambient-isotopy.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Self-avoiding polygons, concatenation and supermultiplicativity; existence of the growth rates by Fekete's lemma.
2. Kesten's pattern theorem for self-avoiding polygons.
3. Knotted patterns and additivity of knot type under connected sum (knot types up to ambient isotopy).
4. Strict inequality of growth rates and exponential decay of the unknotting probability.

## Sources

- [D. W. Sumners and S. G. Whittington, *Knots in self-avoiding walks*, Journal of Physics A: Mathematical and General 21(7) (1988), 1689-1694.](https://doi.org/10.1088/0305-4470/21/7/030)
