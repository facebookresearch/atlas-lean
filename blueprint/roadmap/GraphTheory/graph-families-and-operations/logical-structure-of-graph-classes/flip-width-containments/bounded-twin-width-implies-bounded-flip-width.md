# Bounded twin-width implies bounded flip-width

For every twin-width bound $d$ and every finite radius $r\ge 0$ there is a width $k(r,d)$ such that every finite simple graph $G$ of twin-width at most $d$ satisfies $\mathrm{fw}_r(G)\le k(r,d)$. In particular, every class of bounded twin-width has bounded flip-width.

## Proof idea

The flipper follows an uncontraction sequence of red degree at most $d$. After the round for a partition, all positions reachable on the runner's *next* move lie in the parts within red distance $r$ of the runner's current part. At the singleton partition there are no red edges. For $r\ge 1$ this traps the runner on an isolated vertex. Radius zero follows by restricting the runner's moves in the radius-one game.

## Remarks

The converse fails for ordinary graphs. Graphs of maximum degree at most three have bounded expansion, hence bounded flip-width, but the whole class has unbounded twin-width. In the other direction, complete graphs have twin-width zero and are not weakly sparse. Thus bounded expansion and bounded twin-width are incomparable, although bounded flip-width contains both.

## Depends on

- [Twin-width via red graphs](twin-width.md)
- [Flip-width](../flip-width.md)

## Expansion

Prove the red-ball invariant across one split (Appendix G.1, Claims G.1–G.3). Bound the number of parts needed to clear homogeneous pairs around the runner by counting neighborhood traces. The class conclusion needs only a bound depending on $r,d$, not the sharp shatter-function estimate.

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023; full version arXiv:2302.00352v3, Theorems 2.7 and 7.1, Appendix G.1, and the subcubic counterexample immediately after Theorem 7.1 (citing Bonnet et al., *Twin-width II: small classes*). For the expansion comparison see Theorem 2.5(3) and Example 3.2.
