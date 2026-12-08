# Undecidability with an infinite chessboard frame

Let $L$ be a normal bimodal logic containing $[\mathbf{K4},\mathbf{K4}]$. If some frame in $\mathrm{Fr}\,L$ is an $\infty$-chessboard, then membership of bimodal formulas in $L$ is undecidable. This does not require $L$ to be Kripke complete.

## Depends on

- [Products and commutators of modal logics](products-and-commutators-of-modal-logics.md)
- [Extra axioms of K4](../../soundness-and-completeness-of-normal-modal-logic/k4.md)
- [Bimodal chessboards](bimodal-chessboards.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md): tile types and the edge-matching rule.
- [Undecidability of plane tiling](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md): the plane problem corresponding to the quadrant problem by the plane–quadrant equivalence cited below.
- [Horizontal and vertical ranks in a bimodal model](bimodal-model-ranks.md): the ranks used to recover grid points.
- [Diagonal enumeration of the quadrant grid](diagonal-enumeration-of-the-quadrant-grid.md): grid coordinates are indexed along diagonals, beginning at $(0,0)$.
- [Compactness criterion for Wang tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md): the plane-square form of the finite-to-infinite tiling principle.

## Expansion

The second proof of Theorem 2(ii) reduces **ordinary quadrant tiling** to $L$-satisfiability. The input is a finite set $\Theta$ of oriented Wang tile types. It asks for a map from $\mathbb{N}\times\mathbb{N}$ to $\Theta$ matching horizontal and vertical neighbors. There is no prescribed tile at the origin or recurrence condition. The enumeration orders the positions for the modal encoding; it does not change the tiling problem. The authors state the undecidability of this problem in §5.4, pp. 22–23, and Börger et al. give the plane–quadrant equivalence in Proposition 3.1.3.

The encoding represents grid positions by matching horizontal and vertical ranks in the two modified accessibility relations. If $\varphi_\infty \wedge \varphi_{\mathrm{grid}} \wedge \varphi_\Theta$ is satisfied at the root of a model based on a rooted frame for $[\mathbf{K4},\mathbf{K4}]$, the source extracts a tiling of every $\mathrm{plane}_n$. It uses compactness for these finite prefixes to recover a tiling of the whole quadrant. Conversely, a tiling of the quadrant supplies a valuation satisfying the conjunction at the root of any $\infty$-chessboard.

The proof still needs pages for the rank-forcing formula and its rank witnesses (Lemma 1), the grid and tile formulas and the perfect-rectangle extraction (Lemmas 4 and 8), satisfaction on an $\infty$-chessboard (Lemma 7), and the finite-prefix compactness step in precisely the form used here. The plane-square criterion above does not itself state that finite-prefix result. The link from the quadrant tiling problem to undecidability and the passage between $L$-satisfiability and membership must also be accounted for.

## Sources

- D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, “Products of ‘transitive’ modal logics”, *Journal of Symbolic Logic* 70(3):993–1021, 2005, doi:10.2178/jsl/1122038925. Read in the [authors' copy](https://kuag19.github.io/homepage/prod.pdf): Theorem 2(ii), p. 7; §4, pp. 8–12 (Lemma 1); §5.1, pp. 14–18 (Lemma 4); §5.3, pp. 21–22, equations (60)–(63) and Lemmas 7–8; and §5.4, pp. 22–23 (second proof of Theorem 2(ii)).
- A. Kurucz, “Combining modal logics”, *Handbook of Modal Logic*, Elsevier, 2007, pp. 869–924. Read in the [author's copy](https://kuag19.github.io/homepage/combi.pdf): §3.4, pp. 37–40, especially Lemmas 36–37 and the tiling discussion on pp. 39–40. The handbook's example uses a product of rooted Noetherian linear orders each having an infinite descending chain; the article gives the proof for an arbitrary $\infty$-chessboard frame for $L$.
- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997. Read in the [authors' copy](https://web.eecs.umich.edu/~gurevich/Books/00.pdf): §3.1.1, Definition 3.1.2 and Proposition 3.1.3, p. 89 (domino systems as edge-matching tiles, and a system tiles $\mathbb{Z}\times\mathbb{Z}$ iff it tiles $\mathbb{N}\times\mathbb{N}$).
