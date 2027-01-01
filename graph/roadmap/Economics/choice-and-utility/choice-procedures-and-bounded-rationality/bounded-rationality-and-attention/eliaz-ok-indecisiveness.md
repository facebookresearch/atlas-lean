# Eliaz–Ok indifference or indecisiveness

Choice correspondences that select the undominated elements of a possibly incomplete preference are characterized by the weak axiom of revealed non-inferiority, which weakens WARP to allow indecision between incomparable options.

**Setting.** $X$ is finite and $C$ assigns to each nonempty $S\subseteq X$ a nonempty $C(S)\subseteq S$. WARNI holds if, for every $S$ and $y\in S$: whenever for each $x\in C(S)$ there is $T\ni x$ with $y\in C(T)$, then $y\in C(S)$.

**Theorem (Eliaz and Ok 2006).** $C$ satisfies WARNI if and only if there is a strict partial order $\succ$ on $X$ (equivalently, a preorder with strict part $\succ$) with

$$
C(S)=\{x\in S:\ \nexists y\in S,\ y\succ x\}\quad\text{for all nonempty }S\subseteq X .
$$

The relation is unique: $x\succ y$ iff $x\ne y$ and $C(\{x,y\})=\{x\}$. When $C$ satisfies WARP the relation is the strict part of a complete preorder, so WARNI is strictly weaker than WARP and the gap reflects incomparability rather than indifference.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Necessity: if $y\notin C(S)$, finiteness and transitivity give $x\in C(S)$ with $x\succ y$, and then $y\notin C(T)$ for every $T\ni x$.
- Sufficiency: define $\succ$ from binary choice; WARNI applied to pairs and triples yields transitivity.
- Show by induction on menu size that WARNI forces $C(S)$ to be exactly the undominated set.

## Sources

- [Indifference or indecisiveness? Choice-theoretic foundations of incomplete preferences](https://doi.org/10.1016/j.geb.2005.06.007) — Eliaz, K. and Ok, E. A. (2006), Games and Economic Behavior 56, 61–86.
