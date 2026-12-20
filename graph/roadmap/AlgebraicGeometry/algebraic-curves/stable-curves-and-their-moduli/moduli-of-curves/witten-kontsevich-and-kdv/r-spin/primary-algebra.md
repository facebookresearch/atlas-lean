# The genus-zero $r$-spin Frobenius manifold

For an integer $r\ge 2$ let $f$ be $F_0^{(r)}$ with all positive descendant times set to zero. Write $t^a=t_0^a$ for $0\le a\le r-2$ and $\partial_a=\partial/\partial t^a$. The primary product on the complexified state space has structure constants

$$
(\partial_a\bullet_t\partial_b)^c=\sum_{j=0}^{r-2}\eta^{jc}\partial_a\partial_b\partial_j f(t),
\qquad \eta^{jc}=\delta_{j+c,r-2}.
$$

**Theorem.** With this product, metric $\eta$ and unit $\partial_0$, the $r$-spin Frobenius manifold is isomorphic to the canonical Frobenius manifold (identification attributed to Witten, 1993) on the base of the versal deformation of the $A_{r-1}$ singularity. In particular, there is a polynomial change of the coordinates $(t^1,\ldots,t^{r-2})$ to $(s_1,\ldots,s_{r-2})$ with polynomial inverse in which the tangent algebra is

$$
\mathbb C[X]\bigg/\left(X^{r-1}+\sum_{j=1}^{r-2}s_j X^{r-2-j}\right).
$$

It is semisimple wherever the polynomial has $r-1$ distinct roots. For $r=2$ the parameter list is empty and the polynomial is $X$.

## Depends on

- [Normalized $r$-spin descendants and their partition function](descendants.md)
- [Primary products and WDVV](../../cohfts-and-frobenius-manifolds/wdvv-associativity-equations-from-cohfts.md)
- [Dubrovin Frobenius manifolds](../../cohfts-and-frobenius-manifolds/dubrovin-frobenius-manifold.md)
- [Semisimplicity of the tangent algebra](../../cohfts-and-frobenius-manifolds/semisimple-frobenius-manifolds-and-canonical-coordinates.md)

## Proof depends on

- [Witten's class and the $r$-spin cohomological field theory](witten-class.md)
- [Genus-zero boundary and WDVV relations](../../tautological-ring/genus-zero-psi-and-wdvv-boundary-relations.md)
- [Associativity from a cohomological field theory](../../cohfts-and-frobenius-manifolds/wdvv-associativity-equations-from-cohfts.md)

## Expansion

Separate the genus-zero initial correlators and recursion, the dispersionless hierarchy, and the identification of its primary potential with the potential on the deformation space.

## Sources

- [T. J. Jarvis, T. Kimura and A. Vaintrob, *Moduli spaces of higher spin curves and integrable hierarchies* (arXiv:math/9905034v4, Theorems 5.6 and 7.6, Proposition 7.7 and Corollary 7.8)][jarvis2001higher].
- [C. Faber, S. Shadrin and D. Zvonkine, *Tautological relations and the $r$-spin Witten conjecture* (arXiv:math/0612510v3, §2.1, p. 8, Definition 2.4 and preceding product; §4.1, pp. 27–28, semisimplicity)][faber2010tautological].
- E. Witten, *Algebraic geometry associated with matrix models of two-dimensional gravity*, in *Topological Methods in Modern Mathematics*, Publish or Perish, 1993, pp. 235–269.

[jarvis2001higher]: https://arxiv.org/abs/math/9905034v4
[faber2010tautological]: https://arxiv.org/abs/math/0612510v3
