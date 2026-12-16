# Differential of a sum of homomorphisms of abelian varieties

Let $k$ be a field, $A$ and $B$ abelian varieties over $k$ and $\alpha, \beta \colon A \to B$
homomorphisms. Then the differential at the identity of their sum $\alpha + \beta$, formed with the
group structure of $B$, is the sum of their differentials:
$d(\alpha + \beta)_0 = (d\alpha)_0 + (d\beta)_0 \colon T_0 A \to T_0 B$. In particular,
multiplication $n_A$ by an integer $n > 0$ on $A$ has differential $(d n_A)_0 = n$ on $T_0 A$.

**Proof sketch.** The differential of the multiplication $m_B$ at $(0, 0)$ is the addition
$T_0 B \times T_0 B \to T_0 B$, as $m_B(b, 0) = b = m_B(0, b)$; the chain rule for
$m_B \circ (\alpha, \beta)$ then gives the sum.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-scheme.md), for abelian varieties, the abelian schemes over
  $\operatorname{Spec} k$
- [Group schemes over a base](group-schemes-over-a-base.md), for the group structure of $B$ and
  its homomorphisms
- [Tangent space at the identity of a group scheme](tangent-space-at-the-identity.md), for the
  differentials

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.0 (16 March 2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: the proof of Theorem I.7.2, p. 33 ("The
  differential of a homomorphism $\alpha \colon A \to B$ of abelian varieties is a linear map
  $(d\alpha)_0 \colon \operatorname{Tgt}_0(A) \to \operatorname{Tgt}_0(B)$. It is true, but not
  quite obvious, that $d(\alpha + \beta)_0 = (d\alpha)_0 + (d\beta)_0$ \[…\] Therefore,
  $(d n_A)_0 = n$").
