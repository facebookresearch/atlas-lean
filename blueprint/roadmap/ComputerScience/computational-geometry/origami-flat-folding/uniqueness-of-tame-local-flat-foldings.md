# Uniqueness of tame local flat foldings

This page asks how much freedom there is in mapping a tame crease pattern flat onto the plane before any layer order is chosen. A tame pattern may have infinitely many creases.

A *crease pattern* $P$ is a subset of the plane together with a system of (possibly infinitely many) *creases*, open line segments, rays or lines, each of which has an open neighborhood within which it is the only crease. A *local flat folding* of $P$ is a continuous map $\varphi$ from $P$ to the plane that is an isometry on every open subset meeting no crease, and that identifies the two points of each pair of mirror images across $c$ in every open subset containing a single crease $c$. A point is *crumpled* if every neighborhood of it meets infinitely many creases. A crease pattern is *tame* if it is defined on a simply connected open set, has no crumpled points, and any two of its points are joined by a curve of finite length inside it. A local flat folding is *determined up to rigid motion* when every other local flat folding of $P$ is obtained from it by following it with a rigid motion (an isometry) of the plane.

**Lemma.** For a tame crease pattern a local flat folding is again determined up to rigid motion.

## Depends on

- [Definition of flat foldings of crease patterns](definition-of-flat-foldings-of-crease-patterns.md)
- [Tame crease patterns](tame-crease-patterns.md)

## Proof depends on

None.

## Expansion

Tameness is what makes infinite crease patterns tractable: a finite-length curve crosses only finitely many creases, so composing finitely many reflections propagates a local folding from one crease to any other.

## Sources

- David Eppstein, "Computational Complexities of Folding", Journal of Information Processing 33, pp. 954–973, 2025, <https://doi.org/10.2197/ipsjjip.33.954>; read in arXiv:2410.07666v1, <https://arxiv.org/abs/2410.07666v1>: Section 6.1, the lemma that a local flat folding of a tame crease pattern is unique up to rigid motion (the analogue of obs:local), in the numbering of that version.
