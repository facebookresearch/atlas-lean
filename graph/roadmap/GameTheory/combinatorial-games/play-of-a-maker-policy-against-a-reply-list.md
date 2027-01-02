# Play of a Maker policy against a list of replies

In a Maker–Breaker game on an infinite board, Maker's strategy can be given as a policy that chooses a new cell from the number of moves left and the cells taken so far, and Breaker as a list of replies. Together they determine the whole play.

**Setting.** Let $X$ be an infinite set, whose elements are called *cells*. A *policy* is a function $\sigma$ that assigns a cell $\sigma(r,M,B)\in X$ to every natural number $r$ and all finite sets $M,B\subseteq X$. It is *fresh* if $\sigma(r,M,B)\notin M\cup B$ for all $r$, $M$ and $B$, including those that never occur in a play. A *reply list* is a sequence $\beta=(\beta_0,\beta_1,\dots)$ of cells.

**Definition.** Let $m\ge1$. The **play of $\sigma$ against $\beta$ with $m$ Maker moves** is the sequence of positions $(M_k,B_k)$, $0\le k\le m$, given by $M_0=B_0=\varnothing$ and, for $0\le k<m$,

$$M_{k+1}=M_k\cup\{\sigma(m-k,M_k,B_k)\},\qquad B_{k+1}=B_k\cup\{\beta_k\}.$$

So $r=m-k$ is the number of Maker moves left, the move of round $k$ included, and $(M_k,B_k)$ is the position after $k$ complete rounds. The *final position* is $(M_m,B_{m-1})$, reached by Maker's $m$-th move and before any answer to it. The reply list is **legal** for this play if $\beta_k\notin M_{k+1}\cup B_k$ for every $k<m-1$, that is, if each of the first $m-1$ replies is a cell that is free when it is made. Nothing is required of the later replies.

Let $\mathcal F$ be a family of finite subsets of $X$. The policy $\sigma$ **reaches $\mathcal F$ by Maker's $m$-th move** if $\sigma$ is fresh and, for every reply list that is legal for the play with $m$ Maker moves, $M_m$ contains a member of $\mathcal F$.

## Context

Undergraduate level. Maker moves first and only Maker has a goal; Breaker wins by preventing it. The board is infinite, so a free cell always exists and fresh policies exist. Unlike the recursive definition of [Maker winning within $p$ moves](fast-van-der-waerden-game/maker-wins-within.md) for sets of natural numbers, which says that a win can be forced, this one names the strategy and records every position of a play.

## Depends on

None.

## Proof depends on

None.

## Expansion

A good expansion:

- checks the conventions for Maker–Breaker games (who moves first, what Maker must claim, finite and infinite boards) against Hefetz, Krivelevich, Stojaković and Szabó and against Beck, and gives the exact section or page for each;
- says which parts come from those books and which are only the notation of this page: the policy as a function of the number of moves left and the two sets of claimed cells, the reply list, and the positions $(M_k,B_k)$;
- defines policies, positions, legal reply lists and reaching a family of target sets in Lean, for an arbitrary infinite set of cells.

## Sources

- D. Hefetz, M. Krivelevich, M. Stojaković and T. Szabó, *Positional Games*, Oberwolfach Seminars 44, Birkhäuser, 2014 (not read; unverified): Maker–Breaker games, in which Maker tries to claim a whole member of a family of target sets.
- J. Beck, *Combinatorial Games: Tic-Tac-Toe Theory*, Cambridge University Press, 2008 (not read; unverified): the same games on infinite boards, with target shapes in the square lattice.
