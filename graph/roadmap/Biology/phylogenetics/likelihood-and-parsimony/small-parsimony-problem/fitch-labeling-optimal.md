# Fitch's top-down labeling is optimal

Let $S$ be a finite set of states, $\sigma$ observed states, $\mathrm{ch}$ a choice function as on the page [Fitch's top-down labeling](fitch-labeling.md), and $t$ a tree with [unit costs](is-unit-cost.md). Let $s = \mathrm{ch}(F(t))$ be Fitch's root state and $z = \ell(t, s)$ Fitch's labeling of $t$, and let $m$ be the count returned by [Fitch's algorithm](fitch.md) on $t$. Then:

1. $z$ with root state $s$ [agrees](agrees.md) with $\sigma$;
2. the [total cost](edge-cost.md) of $z$ is the count: $C(t, s, z) = m$;
3. $z$ is optimal: $C(t, s, z) \le C(t, s', z')$ for every state $s'$ and every labeling $z'$ with root state $s'$ that agrees with $\sigma$.

This includes the single-leaf tree $t = l$: there $F(t) = \{\sigma(l)\}$, so $s = \sigma(l)$, $z$ is empty and $C(t, s, z) = m = 0$.

## Depends on

- [Fitch's top-down labeling](fitch-labeling.md)
- [Fitch's algorithm](fitch.md)
- [Tree with unit costs on every edge](is-unit-cost.md)
- [Labeling agrees with the observed leaf states](agrees.md)
- [Total substitution cost of a labeling](edge-cost.md)

## Proof depends on

- [Fitch's algorithm computes the small-parsimony score](fitch-score-eq.md)
- [Sankoff's cost is a lower bound](sankoff-le-edge-cost.md)

## Sources

- *Algorithms for Phylogenetic Reconstructions*, lecture notes, Bielefeld University, summer 2019 version (prefaces by M. Vingron, J. Stoye, H. Luz and R. Wittler), <https://gi.cebitec.uni-bielefeld.de/_media/teaching/2019summer/phylogeny/phylogeny_ss19.pdf>, §5.2, p. 29 (after both phases a most parsimonious labeling is returned, whatever states the arbitrary choices pick; the number of unions in the bottom-up phase is the minimum total cost).
- Y. Inbar and T. Hartman (scribes; lecturer R. Shamir), *Algorithms for Molecular Biology*, Lecture 8, Tel Aviv University, December 18, 2000, based on a scribe by G. Shavit and C. Linhart (January 31, 1999), section "Small Parsimony" (the labeled tree has as many changes as there were empty intersections in step 1). <https://www.cs.tau.ac.il/~rshamir/algmb/00/scribe00/html/lec08/node7.html>
