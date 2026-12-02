# Compactness of the boundary of the future under focusing

**Theorem.** In a globally hyperbolic spacetime, let $S$ be a compact spacelike submanifold of codimension two. If every future-directed null geodesic orthogonal to $S$ is defined up to a common affine parameter $a$ and has a focal point of $S$ no later than $a$, then the boundary $\partial J^{+}(S)$ of the causal future of $S$ is swept out by these geodesics up to parameter $a$, and it is compact.

Setting. $(M, g)$ is a smooth, connected, time-oriented, globally hyperbolic Lorentzian manifold of dimension $n$ (strongly causal, with $J^{+}(p) \cap J^{-}(q)$ compact for all $p, q$), and for $A \subseteq M$, $J^{+}(A)$ is $A$ together with the points reached from $A$ by a future-directed causal curve. Let $S \subseteq M$ be a compact smooth spacelike submanifold of dimension $n - 2$ with two smooth future-directed null vector fields $k_{+}$ and $k_{-}$ normal to $S$, nowhere proportional, so that at each $q \in S$ the future-directed null vectors orthogonal to $T_q S$ are the positive multiples of $k_{+}(q)$ and of $k_{-}(q)$. For $q \in S$ write $\gamma_{q,\pm}(\lambda) = \exp_q(\lambda\, k_{\pm}(q))$ for the affinely parametrized null geodesics orthogonal to $S$, with $\gamma_{q,\pm}(0) = q$. A focal point of $S$ along $\gamma_{q,\pm}$ is a point where a nonzero Jacobi field along $\gamma_{q,\pm}$ that comes from a variation through null geodesics orthogonal to $S$ vanishes.

Suppose that for some $a > 0$, every $\gamma_{q,\pm}$ is defined on $[0, a]$ and has a focal point of $S$ at some parameter in $(0, a]$. Then

$$
\partial J^{+}(S) \subseteq \{\gamma_{q,\pm}(\lambda) : q \in S,\ \pm \in \{+, -\},\ 0 \le \lambda \le a\},
$$

and $\partial J^{+}(S)$ is compact.

## Depends on

None.

## Proof depends on

- [Boundary of the causal future of a compact set](boundary-of-the-causal-future-of-a-compact-set.md)

## Expansion

This node is to be broken down. Its statement needs the pages listed under the Expansion of [the boundary of the causal future of a compact set](boundary-of-the-causal-future-of-a-compact-set.md), together with a page for the null normal exponential map of a spacelike submanifold of codimension two. Once those exist, the proof is short. A point of $\partial J^{+}(S) \setminus S$ lies, by part 3 of that page, on a null geodesic orthogonal to $S$ from some $q \in S$, which after an affine reparametrization is $\gamma_{q,+}$ or $\gamma_{q,-}$, at some parameter $\lambda$ with no focal point of $S$ in $(0, \lambda)$. Since a focal point occurs at some $\mu \le a$, $\lambda \le \mu \le a$. Points of $S$ are the values at $\lambda = 0$. The right-hand side is the image of the compact set $S \times \{+, -\} \times [0, a]$ under the continuous map $(q, \pm, \lambda) \mapsto \gamma_{q,\pm}(\lambda)$, so it is compact, and $\partial J^{+}(S)$, a closed subset of it, is compact.

In the [Penrose singularity theorem](penrose-singularity-theorem.md), [focusing](null-congruence-focusing.md) gives the hypothesis with $a = (n-2)/w$ when every orthogonal null geodesic extends to that parameter.

## Sources

- E. Witten, "Light rays, singularities, and all that", Reviews of Modern Physics 92 (2020), 045004; arXiv:1901.03928v6, Section 5.6 (if every future-going null geodesic orthogonal to the compact surface $W$ extends beyond its first focal point, reached by affine parameter $(D-2)/w$, then each such geodesic meets $\partial J^{+}(W)$ in a compact initial segment, every point of $\partial J^{+}(W)$ is reached along one of them, and $\partial J^{+}(W)$ is compact), using the structure of $\partial J^{+}(W)$ from Sections 5.2–5.3. https://doi.org/10.1103/RevModPhys.92.045004
- G. J. Galloway, "Notes on Lorentzian causality", lecture notes, ESI-EMS-IAMP Summer School on Mathematical Relativity, Vienna, 2014, proof of Theorem 7.1 (compactness of the achronal boundary $\partial I^{+}(\Sigma)$ of a trapped surface $\Sigma$ under future null completeness, by a limit of orthogonal null geodesics). https://www.math.miami.edu/~galloway/vienna-course-notes.pdf
