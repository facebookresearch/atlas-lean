# Manifold net size under a lower reach bound

**Lemma (Fefferman–Mitter–Narayanan, Corollary 6).** Let $d\ge 1$, $V>0$, and $0<\tau<1$. Let $M$ be a compact, embedded, boundaryless $d$-dimensional $C^2$ submanifold of the unit ball of a separable Hilbert space $\mathcal H$. Suppose $M$ has $d$-dimensional volume at most $V$ and reach at least $\tau$, meaning that every point at distance less than $\tau$ from $M$ has a unique nearest point in $M$. For every $r>0$ there is a finite set $Y\subseteq M$ with

$$
|Y|\le C_d V\bigl(\tau^{-d}+(\tau r)^{-d/2}\bigr)
$$

such that every $x\in M$ lies at Hilbert-space distance strictly less than $\sqrt{\tau r}$ from some $y\in Y$. The constant $C_d$ depends only on $d$.

**Proof idea.** For $0<\rho\le\tau$, greedily select points at pairwise distance at least $\rho$. The proof of Corollary 6 uses Claim 1 to bound the volume of $M$ inside the ball of radius $c_d\rho$ about each selected point below by $c'_d\rho^d$, for constants $0<c_d<1/2$ and $c'_d>0$ depending only on $d$. These balls are disjoint, so the total volume bounds the number of selected points. The selection stops only when every point is within distance strictly less than $\rho$ of a selected point. Use $\rho=\sqrt{\tau r}$ if $\sqrt{\tau r}\le\tau$; otherwise a $\tau$-net suffices. The local tangent graph under a unit reach bound is used in establishing Claim 1.

## Depends on

None.

## Proof depends on

- [Local tangent graph under a unit reach bound](local-tangent-graph-under-a-unit-reach-bound.md)

## Sources

- C. Fefferman, S. Mitter and H. Narayanan, *Testing the manifold hypothesis*, Journal of the American Mathematical Society 29(4) (2016), Section 2, Claim 1 (arXiv:1310.0425v2, p. 7), and Section 4, Definition 5 and Corollary 6 with proof (p. 11). <https://doi.org/10.1090/jams/852>
