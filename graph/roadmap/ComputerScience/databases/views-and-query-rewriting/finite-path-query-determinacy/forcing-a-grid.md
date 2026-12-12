# Crocodile can force one of two grid structures

In Escape for the instance produced by the grid-to-query map, for each positive integer $m$ Crocodile can force Fugitive to build a structure isomorphic, with shades suppressed, to either $G_{m+1}$ or $G_k^+$ for some positive $k\le m$. The alternative depends on Fugitive's choices. As in the source, a move is forced in the sense that a deviation allows Crocodile to make Fugitive lose.

## Depends on

- [The two red–green grid structures](grid-gadgets.md)
- [The two-player game of Escape](escape-game.md)

## Proof depends on

- [The map from grid instances to finite path queries](grid-to-query-map.md)
- [Red and green copies of a path query](red-green-requests.md)

The remaining strategy and intermediate-structure obligations are described below.

## Expansion

The proof has three stages: force the initial path structure, extend it or obtain a marked endpoint, and fill out the corresponding grid. Expanding this step requires the intermediate paths and partial grids of §§9 and 12 and the strategies of §§10, 11 and 13, subject to the principles of §8.

## Sources

- G. Głuch, J. Marcinkowski and P. Ostropolski-Nalewaja, [*The First Order Truth Behind Undecidability of Regular Path Queries Determinacy*](https://doi.org/10.4230/LIPIcs.ICDT.2019.15), ICDT 2019, LIPIcs 127, article 15, §7 on forced moves, pp. 15:10–15:11, and Lemma 13.1, p. 15:15.
