# The action augmentation of the monoid bar is a strong deformation retraction

The action augmentation with the monoid as its regular left module is a strong deformation retraction of the underlying bar space.

Let $G$ be a compactly generated Hausdorff topological monoid with strongly nondegenerate identity, and let $E$ be a compactly generated Hausdorff right $G$-space. Give $B(E,G,G)$ the right $G$-action induced by right multiplication on its final $G$-factor.

The action augmentation

$$
\varepsilon:B(E,G,G)\longrightarrow E,\qquad
\varepsilon\bigl(e[g_1,\ldots,g_q]g\bigr)=eg_1\cdots g_qg
$$


is a map of right $G$-spaces. Its section is the degree-zero map $\eta(e)=e[]1$. There is a continuous homotopy $H:[0,1]\times B(E,G,G)\to B(E,G,G)$ with

$$
H(0,b)=b,\qquad H(1,b)=\eta\varepsilon(b),\qquad
H(t,\eta(e))=\eta(e).
$$


Thus $\eta(E)$ is a strong deformation retract of the underlying space $B(E,G,G)$.

## Proof sketch

Write a realized point as $[e[g_1,\ldots,g_q]g;(u_0,\ldots,u_q)]$. Append the final factor $g$ to the monoid string and put $1$ in the last factor. The contraction is represented by

$$
H\bigl(t,[e[g_1,\ldots,g_q]g;u]\bigr)
=
[e[g_1,\ldots,g_q,g]1;
((1-t)u_0,\ldots,(1-t)u_q,t)].
$$


The face and degeneracy identities make this compatible with the realization relations. The last face gives the original point at $t=0$, and the last vertex gives $\eta\varepsilon$ at $t=1$. On $\eta(E)$ the inserted unit is degenerate, so the homotopy fixes the section. This is the appended-unit contraction underlying May's symmetric bar resolution. Its continuous simplicial homotopy realizes by the realization homotopy and product theorems. The augmentation commutes with the right action because multiplication of the final factor by $h$ multiplies its image in $E$ by $h$.

The realization product homeomorphism turns the degreewise right $G$-actions into a continuous right action on the geometric bar.

## Depends on

- [The two-sided geometric bar of a topological monoid](topological-monoid-classifying-bar.md)
- [Homotopies of continuous maps](../../based-spaces-and-maps/homotopy-products-and-retracts/homotopy-of-continuous-maps.md)

## Proof depends on

- [Realization of simplicial homotopies](../../../../simplicial-homotopy-theory/quasi-category-foundations/classical-space-models/topological-realization/realization-simplicial-homotopy.md)
- [Products and topological realization](../../../../simplicial-homotopy-theory/quasi-category-foundations/classical-space-models/topological-realization/realization-product-homeomorphism.md)

## Sources

- J. Peter May, Classifying spaces and fibrations, Memoirs of the American Mathematical Society 1, no. 155 (1975). — [source edition](https://www.math.uchicago.edu/~may/BOOKS/Classifying.pdf), Proposition 7.5, symmetric conclusion for ε:B(Y,G,G)→Y, p. 33; the preceding augmentation and section convention.
- J. Peter May, The Geometry of Iterated Loop Spaces, Lecture Notes in Mathematics 271, Springer, 1972. — [source edition](https://www.math.uchicago.edu/~may/BOOKS/gils.pdf), Propositions 9.8–9.9, p. 49; Corollary 11.10, p. 57.
