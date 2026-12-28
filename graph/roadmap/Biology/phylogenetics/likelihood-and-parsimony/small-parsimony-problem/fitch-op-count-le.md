# Operation bound for Fitch's algorithm

There is a constant $c$ such that for every finite set $S$ of $k$ states, all observed states $\sigma$, every choice function $\mathrm{ch}$ (as on the page [Fitch's top-down labeling](fitch-labeling.md)) and every tree $t$ with $n$ [leaves](../felsenstein-s-pruning-algorithm/num-leaves.md), the [operation count of Fitch's algorithm](fitch-op-count.md) satisfies

$$W_F(t) \le c\, k\, n.$$

Here $n \ge 1$ for every tree, and $k \ge 1$ because $S$ contains the observed state of each leaf. So the bottom-up and the top-down phase together take $O(nk)$ operations for one character.

## Depends on

- [Operation count of Fitch's algorithm](fitch-op-count.md)
- [Fitch's top-down labeling](fitch-labeling.md)
- [Number of leaves of a tree](../felsenstein-s-pruning-algorithm/num-leaves.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. For $m$ characters the algorithm runs once per character, for $O(mnk)$ time in total, $k$ the maximal number of states of a character (§5.2, p. 29 of the first source below, which writes $\sigma$ for $k$).

## Sources

- *Algorithms for Phylogenetic Reconstructions*, lecture notes, Bielefeld University, summer 2019 version (prefaces by M. Vingron, J. Stoye, H. Luz and R. Wittler), <https://gi.cebitec.uni-bielefeld.de/_media/teaching/2019summer/phylogeny/phylogeny_ss19.pdf>, §5.2, p. 29 (each node in $O(k)$ time, both phases in $O(nk)$ time per character, $k$ the maximal number of states of a character, written $\sigma$ there).
- Y. Inbar and T. Hartman (scribes; lecturer R. Shamir), *Algorithms for Molecular Biology*, Lecture 8, Tel Aviv University, December 18, 2000, based on a scribe by G. Shavit and C. Linhart (January 31, 1999), section "Small Parsimony", paragraph "Complexity" ($O(k)$ work per node in each step, $O(nk)$ per character, $n$ the number of nodes there). <https://www.cs.tau.ac.il/~rshamir/algmb/00/scribe00/html/lec08/node7.html>
