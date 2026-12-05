# Tangent space at the identity of a group scheme

Let $k$ be a field and $G$ a group scheme over $k$ with identity $e \in G(k)$. The tangent space of
$G$ at the identity, or Lie algebra, is the $k$-vector space
$\operatorname{Lie}(G) = T_e G = (\mathfrak m_e / \mathfrak m_e^2)^\vee$, the dual of the cotangent
space of the local ring $\mathcal{O}_{G,e}$, whose residue field is $k$; equivalently, the set of
morphisms $\operatorname{Spec} k[\varepsilon] \to G$ over $k$, with $\varepsilon^2 = 0$, restricting
to $e$ on $\operatorname{Spec} k$. A morphism of $k$-schemes $\alpha \colon G \to H$ with
$\alpha(e) = e$ has a differential $d\alpha_e \colon T_e G \to T_e H$, the dual of the map of
cotangent spaces induced by the local ring map $\mathcal{O}_{H,e} \to \mathcal{O}_{G,e}$.

## Depends on

- [Group schemes over a base](group-schemes-over-a-base.md), for the identity of $G$

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Varieties, Section 33.16 (Tag 0B28), tangent spaces through dual numbers.
- J. S. Milne, *Abelian Varieties*, course notes, version 2.0 (16 March 2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: the proof of Theorem I.7.2, p. 33 (the
  differential $(d\alpha)_0 \colon \operatorname{Tgt}_0(A) \to \operatorname{Tgt}_0(B)$).
