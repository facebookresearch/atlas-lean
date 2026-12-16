# The kernel of multiplication by n is finite

Let $A$ be an [abelian variety](../../abelian-schemes/abelian-scheme.md) over a field $k$ and $n \ge 1$
an integer. The kernel $\operatorname{Ker}(n_A) = n_A^{-1}(0)$ of multiplication by $n$, $n_A \colon
A \to A$, has dimension $0$.

Milne's proof: let $L$ be a [symmetric very ample line bundle](symmetric-very-ample-line-bundle.md)
on $A$. By the [theorem of the cube](../../theorem-of-the-cube.md) (its item 4), $n_A^* L \cong
L^{\otimes n^2}$, which is very ample. Let $Z$ be a connected component of $\operatorname{Ker}(n_A)$
with its reduced structure. As $n_A$ maps $Z$ to the point $0$, $(n_A^* L)|_Z$ is trivial, and
$L^{\otimes n^2}|_Z$ is very ample, so $\mathcal{O}_Z$ is very ample; as $Z$ is complete and
connected, it is a point by the
[lemma on a very ample structure sheaf](connected-complete-variety-with-very-ample-structure-sheaf.md).

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$

## Proof depends on

- [A symmetric very ample line bundle on an abelian variety](symmetric-very-ample-line-bundle.md),
  for $L$
- [Theorem of the cube, theorem of the square and the seesaw principle](../../theorem-of-the-cube.md),
  for $n_A^* L \cong L^{\otimes n^2}$ for a symmetric $L$ (its item 4)
- [A connected complete variety with very ample structure sheaf is a point](connected-complete-variety-with-very-ample-structure-sheaf.md),
  for each connected component of the kernel

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, the proof of Theorem 7.2, p. 33, with
  Corollary 5.4, pp. 22–23 ($n_A^* L \cong L^{n^2}$ for a symmetric $L$).
