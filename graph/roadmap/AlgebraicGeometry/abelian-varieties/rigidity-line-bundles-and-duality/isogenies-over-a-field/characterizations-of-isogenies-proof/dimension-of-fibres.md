# Theorem on the dimension of fibres

Let $k$ be an algebraically closed field and $\varphi \colon W \to V$ a dominating regular map of
irreducible varieties over $k$. Then, for every closed point $P$ of $\varphi(W)$,

$$\dim \varphi^{-1}(P) \ge \dim W - \dim V,$$

and there is a nonempty open subset $U$ of $V$ such that, for every closed point $P$ of $U$, the
fibre $\varphi^{-1}(P)$ is nonempty and $\dim \varphi^{-1}(P) = \dim W - \dim V$.

Milne's proof: for the inequality, shrink $V$ to an affine neighbourhood of $P$ on which $P$ is the
zero set of $\dim V$ regular functions; $\varphi^{-1}(P)$ is the zero set of their composites with
$\varphi$, so it has codimension at most $\dim V$ in $W$. For the equality, on affine opens the
function field $k(W)$ has transcendence degree $\dim W - \dim V$ over $k(V)$; the algebraic relations
that express this restrict to nontrivial relations on $\varphi^{-1}(P)$ for every $P$ outside a proper
closed subset of $V$, which bounds $\dim \varphi^{-1}(P)$ from above there.

## Depends on

- [Geometrically reduced variety over a field](../../../../schemes-and-morphisms/schemes-and-varieties-over-a-field/varieties-over-a-field/is-variety.md), for varieties over $k$

## Proof depends on

This node has no prerequisites.

## Sources

- J. S. Milne, *Algebraic Geometry*, course notes, version 5.10 (2008),
  <https://www.jmilne.org/math/CourseNotes/AG510.pdf>: Chapter 10 ("Throughout this chapter, k is an
  algebraically closed field"), Theorem 10.9 (b) and its proof, pp. 155–156 ("Let φ: W → V be a
  dominating regular map of irreducible varieties. Then … (b) if P ∈ φ(W), then dim(φ⁻¹(P)) ≥
  dim(W) − dim(V) for every P ∈ V, with equality holding exactly on a nonempty open subset U of V").
- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, the proof of Proposition 7.1, p. 32
  ("Recall, (AG 10.9) that, for b ∈ α(A), dim α⁻¹(b) ≥ dim A − dim α(A), and that equality holds on
  an open set").
