# Crossing of a logarithmic-width percolated strip

In supercritical bond percolation on the square lattice, this page asks whether the infinite open cluster crosses a long strip, whose width is logarithmic in its length, from its left border to its right border. A yes means that a shortest crossing inside the strip is defined.

Consider bond percolation on $\mathbb{Z}^2$ with edge-open probability $p > p_c = 1/2$, conditioned on the almost-sure events that the open edges have a unique infinite cluster $C^\infty$ and all closed clusters are finite. Let $d$ be a positive integer. For $\alpha > 0$ let $S_\alpha = [0, d] \times [-W/2, W/2]$ be the strip of width $W = \alpha \log d$. Its left border is $\{0\} \times [-W/2, W/2]$ and its right border is $\{d\} \times [-W/2, W/2]$. Let $\tilde D_\alpha$ be the length of a shortest path in $S_\alpha \cap C^\infty$ joining its left border to its right border, with $\tilde D_\alpha = \infty$ when there is no such path. "With high probability" means with probability at least $1 - 1/d^2$.

**Lemma.** There is $\alpha'$ such that for every $\alpha > \alpha'$, with high probability $S_\alpha \cap C^\infty$ contains a path from the left to the right border, so $\tilde D_\alpha < \infty$.

## Depends on

- [Critical probability of the square lattice](../../../../../Probability/percolation/phase-transition/critical-probability-of-the-square-lattice/pc-two-eq-half.md)
- [Percolation critical probability](../../../../../Probability/percolation/phase-transition/percolation-probability-and-critical-point/pc.md)

## Proof depends on

- [Critical probability of the square lattice](../../../../../Probability/percolation/phase-transition/critical-probability-of-the-square-lattice/pc-two-eq-half.md)

## Expansion

The proof uses planar duality: a left-right open crossing of the strip exists unless a closed dual path joins its top and bottom borders, which needs a closed dual cluster of size at least $W$. Closed clusters are subcritical, so their sizes have exponential tails (Aizenman and Newman 1984). With $\alpha$ large, a union bound over the $d$ top-border nodes gives probability at most $1/d^2$. A large finite open cluster is ruled out by Kesten's bound, so the crossing lies in $C^\infty$.

## Sources

- A. Gelblum, E. Fonio, Y. Rodeh, A. Korman and O. Feinerman, *Ant collective cognition allows for efficient navigation through disordered environments*, eLife 9 (2020), e55195. DOI: <https://doi.org/10.7554/eLife.55195>. PMCID: PMC7332297. Appendix 3.1, Lemma 1.
- M. Aizenman and C. M. Newman, *Tree graph inequalities and critical behavior in percolation models*, Journal of Statistical Physics 36 (1984), 107-143. Proposition 5.1.
