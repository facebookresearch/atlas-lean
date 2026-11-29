# Differential of a product of morphisms

Let $k$ be a field, $G$ a $k$-scheme with a $k$-point $e$, $H$ a group scheme over $k$ and
$\alpha, \beta \colon G \to H$ morphisms of $k$-schemes with $\alpha(e) = \beta(e) = e$. Then the
product $\alpha \beta = m_H \circ (\alpha, \beta)$ has differential
$d(\alpha \beta)_e = d\alpha_e + d\beta_e$ at $e$. In particular, multiplication by an integer $n$
on a commutative group scheme $G$ over $k$ has differential $n$ on $\operatorname{Lie}(G)$.

The differential of the multiplication $m_H$ at $(e, e)$ is the addition
$T_e H \times T_e H \to T_e H$, as $m_H(h, e) = h = m_H(e, h)$; the chain rule for
$m_H \circ (\alpha, \beta)$ then gives the sum.

## Depends on

- [Group schemes over a base](group-schemes-over-a-base.md), for the multiplication of $H$
- [Tangent space at the identity of a group scheme](tangent-space-at-the-identity.md), for the
  differentials

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: the proof of Theorem I.7.2, p. 33
  ("$d(\alpha + \beta)_0 = (d\alpha)_0 + (d\beta)_0$ \[…\] Therefore, $(d n_A)_0 = n$").
