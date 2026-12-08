# Bimodal chessboards

Let $F=(W,R_1,R_2)$ be a frame for $[\mathbf{K4},\mathbf{K4}]$ with a world $r$ from which every world of $W$ is reachable by a finite path of steps along $R_1$ or $R_2$, allowing the empty path. For $k \in \mathbb{N}$, $F$ is a *$k$-chessboard* if there is a Kripke model $M$ based on $F$ whose valuation satisfies the following conditions for the variables $h,v$ of the [rank construction](bimodal-model-ranks.md):

- The truth of $v$ is constant along every $R_1$ edge.
- The truth of $h$ is constant along every $R_2$ edge.
- There is a world $x$ with $\mathrm{hr}_M(x)=\mathrm{vr}_M(x)=k$.

The frame $F$ is an *$\infty$-chessboard* if there is a **single** model $M$ based on $F$ satisfying the first two conditions and, for every $k \in \mathbb{N}$, containing a world $x_k$ with $\mathrm{hr}_M(x_k)=\mathrm{vr}_M(x_k)=k$.

## Depends on

- [Products and commutators of modal logics](products-and-commutators-of-modal-logics.md)
- [Extra axioms of K4](../../soundness-and-completeness-of-normal-modal-logic/k4.md)
- [Horizontal and vertical ranks in a bimodal model](bimodal-model-ranks.md)

## Proof depends on

None.

## Sources

- D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, “Products of ‘transitive’ modal logics”, *Journal of Symbolic Logic* 70(3):993–1021, 2005, doi:10.2178/jsl/1122038925. Read in the [authors' copy](https://kuag19.github.io/homepage/prod.pdf): §3, p. 5 (rooted frame) and p. 6 (conditions (cb1)–(cb3) and the definition of an $\infty$-chessboard).
