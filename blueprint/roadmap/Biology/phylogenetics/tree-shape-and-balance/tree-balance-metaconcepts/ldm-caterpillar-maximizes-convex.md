# The caterpillar uniquely maximizes convex leaf depth metaconcepts

Let $f:\mathbb{R}_{\ge0}\to\mathbb{R}$ be strictly increasing and convex on $\mathbb{R}_{\ge1}$ and let $\Phi^{\Delta}_f$ be the [leaf depth metaconcept](leaf-depth-metaconcept.md). For every $n\ge1$, the caterpillar $T^{cat}_n$ is the unique maximizer of $\Phi^{\Delta}_f$ on $\mathcal{T}^\ast_n$, and hence also on $\mathcal{BT}^\ast_n$.

## Depends on

- [Leaf depth metaconcept](leaf-depth-metaconcept.md)

## Proof depends on

None.

## Expansion

Refining a vertex with at least three children into a binary pair raises the depths of some leaves by one and changes no other depth, so a non-binary tree is beaten by a binary one. Among binary trees, let a cherry $x,y$ hang from $u$, with $d=\delta(x)$, and move it below a leaf $z$ with $\delta(z)>\delta(u)$. The new tree $T'$ satisfies $\Phi^\Delta_f(T)-\Phi^\Delta_f(T')=\big(2f(d)-f(d-1)-f(d')\big)+\big(f(\delta(z))-f(d')\big)$, where $d'=\delta(z)+1\ge d+1$. For $n\ge3$ every depth involved is at least $1$. The first bracket is at most $2f(d)-f(d-1)-f(d+1)\le0$ by monotonicity and convexity, and the second is negative by strict increase, so each move strictly increases the value; repeated moves reach the caterpillar. Convexity cannot simply be dropped. As a derived example, the strictly increasing, concave $f(\delta)=-1/(\delta+1)$ gives the caterpillar and the fully balanced tree with $4$ leaves the same score $-4/3$. The hypotheses on $\mathbb{R}_{\ge1}$ are the source's: for $n\ge2$ its $f$ is defined on $\mathbb{R}_{\ge1}$, since the minimal leaf depth is $1$ (Section 2.1, p. 8). For $n=1$ there is a single tree. Together with the [binary minimizers](ldm-sackin-minimizers-convex.md), this is the source's statement that $\Phi^\Delta_f$ is an imbalance index on both $\mathcal{T}^\ast_n$ and $\mathcal{BT}^\ast_n$.

## Sources

- Mareike Fischer, Tom Niklas Hamann, Kristina Wicke, "Metaconcepts of rooted tree balance", *Bulletin of Mathematical Biology* 87(9) (2025), 134, <https://doi.org/10.1007/s11538-025-01509-y> (preprint arXiv:2506.08614), Proposition 3.30 and the first two parts of its proof (pp. 39–41); domain of $f$, Section 2.1 (p. 8).
