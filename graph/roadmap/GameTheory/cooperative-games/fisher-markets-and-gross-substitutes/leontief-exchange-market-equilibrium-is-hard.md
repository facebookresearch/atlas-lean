# Codenotti–Saberi–Varadarajan–Ye: Leontief exchange economies encode bimatrix games

Nash equilibria of any bimatrix game with positive payoffs correspond one-to-one to the equilibria of a Leontief exchange economy built in polynomial time; consequently uniqueness and existence questions for Leontief economies are NP-hard, and finding an equilibrium is at least as hard as two-player Nash.

**Theorem (Codenotti, Saberi, Varadarajan and Ye, 2006).** A *Leontief exchange economy* in the source's pairing form is given by a nonnegative square matrix $F = (f_{ij})$ of size $\ell$: trader $j$ owns one unit of good $j$ and has utility $u_j(x) = \min_{i : f_{ij} \ne 0} x_i / f_{ij}$, so column $j$ of $F$ must have a nonzero entry for $u_j$ to be defined. The equilibrium conditions below are invariant under multiplying $\pi$ by a positive scalar, so prices are normalized: an *equilibrium* is a price vector $\pi \in \mathbb R_{\ge 0}^{\ell}$ with $\sum_i \pi_i = 1$ such that for each trader $j$ the quantity $\beta_j = \pi_j / \sum_k f_{kj} \pi_k$ is well defined (that is, $\sum_k f_{kj} \pi_k > 0$) and, for each good $i$, $\sum_j f_{ij} \beta_j \le 1$; trader $j$ then consumes the bundle $\beta_j$ times column $j$ of $F$. Let $(A, B)$ be a bimatrix game with $n \times m$ matrices whose entries are all positive, and let $F = \begin{pmatrix} 0 & A \\ B^{\mathsf T} & 0 \end{pmatrix}$, an economy with $n + m$ traders and goods (the *two-groups* economy). Then:

- (i) there is a one-to-one correspondence between the Nash equilibria of $(A, B)$ and the equilibria of this economy, under which a pure strategy is played with positive probability exactly when the good held by the corresponding trader has positive price; so a polynomial-time algorithm finding an equilibrium of two-groups Leontief economies would give one finding a Nash equilibrium of bimatrix games;
- (ii) for Leontief economies that are guaranteed to have at least one equilibrium, deciding whether there is more than one (normalized) equilibrium, and deciding whether there is an equilibrium in which the prices of a given set of goods are positive, are $\mathrm{NP}$-hard;
- (iii) deciding whether a given Leontief exchange economy has an equilibrium is $\mathrm{NP}$-hard.

All counting of equilibria refers to normalized price vectors, that is, to equilibria up to positive scaling of prices; without the normalization every equilibrium would come with a ray of rescaled copies (for $A = B = (1)$, all $(t, t)$ with $t > 0$) and the uniqueness question would be trivial. Since equilibria of Leontief economies can be irrational, these problems are stated as $\mathrm{NP}$-hard rather than $\mathrm{NP}$-complete. Combined with the $\mathrm{PPAD}$-completeness of computing a Nash equilibrium of a two-player game, (i) shows that finding an equilibrium of two-groups Leontief economies is $\mathrm{PPAD}$-hard.

## Expansion

Nash equilibria of $(A, B)$ are the nonzero solutions $w \ge 0$ of the linear complementarity problem $H w + z = \mathbf 1$, $w^{\mathsf T} z = 0$, $z \ge 0$, with $H = F$. From an equilibrium of the economy, the vector of utility values $\beta$ solves this problem; conversely, a solution $w \ne 0$ yields equilibrium prices as a positive solution of a linear system $C \sigma = \sigma$ with a column-stochastic matrix built from $w$, whose existence the source proves. Statement (ii) transfers Gilboa and Zemel's hardness results for Nash equilibria of bimatrix games, the non-uniqueness question being the complement of the $\mathrm{coNP}$-complete uniqueness problem. For (iii), given an economy and goods $1, \dots, k$, one adds $k$ traders, the $(n + j)$-th owning a new good and wanting only good $j$; the new economy has an equilibrium if and only if the original one has an equilibrium in which goods $1, \dots, k$ are priced positively.

Key unstated prerequisites needed before this node is ready for formalization:

- Leontief utilities, the pairing-model equilibrium conditions and the distinction from quasi-equilibria.
- The linear complementarity formulation of bimatrix Nash equilibria.
- The positive solution of $C \sigma = \sigma$ for the column-stochastic matrices arising in the correspondence.
- Gilboa and Zemel's $\mathrm{NP}$-hardness and $\mathrm{coNP}$-completeness results for properties of Nash equilibria of two-player games.

## Depends on

- [Arrow–Debreu exchange market and competitive equilibrium](../exchange-economies/arrow-debreu-exchange-market-and-competitive-equilibrium.md)
- [Computing a Nash equilibrium of a two-player game is PPAD-complete](../../noncooperative-games/nash-s-theorem/complexity-of-nash-equilibria-ppad-and-cls/two-player-nash-ppad-complete.md)

## Proof depends on

- [Arrow–Debreu exchange market and competitive equilibrium](../exchange-economies/arrow-debreu-exchange-market-and-competitive-equilibrium.md)
- [Computing a Nash equilibrium of a two-player game is PPAD-complete](../../noncooperative-games/nash-s-theorem/complexity-of-nash-equilibria-ppad-and-cls/two-player-nash-ppad-complete.md)

## Sources

- Bruno Codenotti, Amin Saberi, Kasturi Varadarajan and Yinyu Ye, "Leontief economies encode nonzero sum two-player games", *Proceedings of the 17th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2006)*, 2006, 659–667, [https://doi.org/10.1145/1109557.1109629](https://doi.org/10.1145/1109557.1109629) (main results, stated in the abstract).
- Bruno Codenotti, Amin Saberi, Kasturi Varadarajan and Yinyu Ye, "Leontief economies encode nonzero sum two-player games", Electronic Colloquium on Computational Complexity, Report TR05-055, 2005, [https://eccc.weizmann.ac.il/report/2005/055/](https://eccc.weizmann.ac.il/report/2005/055/) (Section 2 for the linear complementarity problem and the pairing model; Section 3, Lemmas 1 and 2, Proposition 3, Theorem 4 and Corollary 5 for the correspondence; Section 4, Theorem 6 for uniqueness and positive prices and Theorem 7 for existence; numbering may differ in the proceedings version).
