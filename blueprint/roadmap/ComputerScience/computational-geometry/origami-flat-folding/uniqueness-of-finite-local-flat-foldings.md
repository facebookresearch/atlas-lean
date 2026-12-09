# Uniqueness of finite local flat foldings

This page asks how much freedom there is in mapping a finite crease pattern on a connected region flat onto the plane, before any layer order is chosen. It also asks whether such a map can be computed efficiently.

A *crease pattern* $P$ is a subset of the plane together with a system of *creases*, open line segments, rays or lines, each of which has an open neighborhood within which it is the only crease; $P$ is *finite* when it has finitely many creases, say $n$ of them. Here the underlying set of $P$ is a connected open subset of the plane, so that any two of its points are joined by a path inside it (without connectedness, separate pieces could be moved independently). A *local flat folding* of $P$ is a continuous map $\varphi$ from $P$ to the plane that is an isometry on every open subset meeting no crease, and that identifies the two points of each pair of mirror images across $c$ in every open subset containing a single crease $c$. A local flat folding is *determined up to rigid motion* when every other local flat folding of $P$ is obtained from it by following it with a rigid motion (an isometry) of the plane. *Linear time* means time $O(n)$ in the number $n$ of creases.

**Lemma.** Let $P$ be a finite crease pattern whose underlying set is a connected open subset of the plane. Then a local flat folding is determined up to rigid motion when it exists and can be found in linear time.

## Depends on

- [Definition of flat foldings of crease patterns](definition-of-flat-foldings-of-crease-patterns.md)

## Proof depends on

None.

## Sources

- David Eppstein, "Computational Complexities of Folding", Journal of Information Processing 33, pp. 954–973, 2025, <https://doi.org/10.2197/ipsjjip.33.954>; read in arXiv:2410.07666v1, <https://arxiv.org/abs/2410.07666v1>: Section 2, the observation (obs:local) that a local flat folding of a finite crease pattern is essentially unique and can be constructed in linear time, in the numbering of that version.
