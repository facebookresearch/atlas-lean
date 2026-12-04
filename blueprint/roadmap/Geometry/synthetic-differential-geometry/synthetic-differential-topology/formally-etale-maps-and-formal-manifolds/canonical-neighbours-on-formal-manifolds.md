# Canonical neighbour relations on formal manifolds

Let $\mathcal E$ be an elementary topos, let $k$ be an external commutative
ring, and let $R$ be a commutative $k$-algebra object satisfying Axiom $1''$.
Fix $r,n\geq0$. Let $M$ be a formal $n$-manifold with an external atlas
$\phi_i:U_i\rightarrowtail M$. Write $C^{U_i}_r$ for the canonical model
relation and $A_i\rightarrowtail M\times M$ for its image under
$\phi_i\times\phi_i$.

Assume the following exactness for this atlas and this family of subobjects:

1. Every base change of $\{\phi_i\}$ is jointly epimorphic.
2. The family $\{A_i\}$ has a join in $\mathrm{Sub}(M\times M)$, and every
   pullback of that join is the join of the pulled-back $A_i$.

Then there is exactly one relation $C^M_r\rightarrowtail M\times M$ such
that every monic formally étale map $\phi:U\rightarrowtail M$ from an
$n$-dimensional model object creates $C^M_r$ from $C^U_r$. It is

$$
C^M_r=\bigvee_i A_i.
$$

Thus the created relation is independent of the atlas. Its elementwise
notation is $x\sim_r y$. The hypotheses require only the indicated join
and universal cover, not arbitrary external unions in an elementary topos.
Use $D_r(0)=1$ in dimension zero; no inverse of $2$ is assumed.

## Proof sketch

On each overlap $U_i\times_MU_j$, the projections are monic formally étale,
have model domains and create the model relations. Universality of the
join therefore makes each $\phi_j$ create the joined relation. The same
overlap argument applies to any model chart $U\to M$. For uniqueness, pull
back a universally joint-epic atlas at the first point of a related pair;
chart creation then identifies its second point locally in the same chart.

## Depends on

- [Formal manifolds](formal-manifold.md)
- [Model neighbour relations are independent of coordinates](model-neighbours-are-coordinate-independent.md)
- [Creation of a binary relation by a map](relation-creation.md)
- [The Kock–Lawvere axiom for D_k(n)](../../kock-lawvere-axiom/higher-order-infinitesimals-and-taylor-formulae/kock-lawvere-axiom-for-d-k-n.md)
- [Elementary topos](../../../../CategoryTheory/topos-theory/elementary-toposes/is-topos.md)

## Proof depends on

- [Model embeddings create the coordinate neighbour relation](model-embeddings-create-neighbours.md)
- [Model neighbour relations are independent of coordinates](model-neighbours-are-coordinate-independent.md)
- [Pullbacks of D-étale maps](pullbacks-of-d-etale-maps.md)
- [Formally étale subobjects of model objects are model objects](formally-etale-subobjects-are-models.md)
- [Formally étale model subobjects create the neighbour relation](formally-etale-subobjects-create-neighbours.md)
- [Maps of coordinate monads preserve their order](maps-of-coordinate-monads.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, Proposition I.17.4 and its chart-image
  union proof, using Lemmas 17.2–17.3 and the section's good exactness
  assumptions; Exercise 17.2 and Appendix B explain pullback-stable covering
  families. The coordinate compatibility step uses Corollary I.6.5, hence
  only Axiom $1''$ of the standing general Weil axiom. The two explicit
  exactness hypotheses above are the join and cover properties used in this
  proof, not an identification of elementary topoi with complete ones.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
