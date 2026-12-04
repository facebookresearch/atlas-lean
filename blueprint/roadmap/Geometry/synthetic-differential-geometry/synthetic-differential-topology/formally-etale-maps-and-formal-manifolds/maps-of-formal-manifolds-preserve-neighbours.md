# Maps of formal manifolds preserve neighbour relations

Let $\mathcal E$ be an elementary topos, let $k$ be an external commutative
ring, and let $R$ be a commutative $k$-algebra object satisfying Axiom $1''$.
Fix $r\geq0$. Let $M,N$ be formal manifolds, of possibly different
dimensions, each with an external atlas satisfying the exactness hypotheses
of the canonical-neighbour theorem: the atlas is universally jointly epic
and its $r$-relation images have a pullback-stable join. Let $C^M_r,C^N_r$
be the canonical relations supplied by that theorem.

For every morphism $f:M\to N$, $f\times f$ restricts to a morphism

$$
C^M_r\longrightarrow C^N_r.
$$

Equivalently, $x\sim_r y$ implies $f(x)\sim_r f(y)$ at all parameter
objects. No linearity, inverse-two, field, or equal-dimension assumption is
imposed on $f$ or the setting.

## Proof sketch

Pull back a model atlas of $N$ along $f$ and refine it by a model atlas of
$M$. The resulting model subobjects cover $M$ and create its neighbour
relation. On such a piece $U\to V$, choose model embeddings into coordinate
spaces. Lemma I.17.2 lifts the source coordinate monad to $U$, and
Corollary I.6.5 sends it into the target coordinate monad. Chart creation
then gives the claimed preservation, and the universal cover detects it.

## Depends on

- [Formal manifolds](formal-manifold.md)
- [Canonical neighbour relations on formal manifolds](canonical-neighbours-on-formal-manifolds.md)
- [The Kock–Lawvere axiom for D_k(n)](../../kock-lawvere-axiom/higher-order-infinitesimals-and-taylor-formulae/kock-lawvere-axiom-for-d-k-n.md)
- [Elementary topos](../../../../CategoryTheory/topos-theory/elementary-toposes/is-topos.md)

## Proof depends on

- [Canonical neighbour relations on formal manifolds](canonical-neighbours-on-formal-manifolds.md)
- [Maps of coordinate monads preserve their order](maps-of-coordinate-monads.md)
- [Model embeddings create the coordinate neighbour relation](model-embeddings-create-neighbours.md)
- [Formally étale subobjects of model objects are model objects](formally-etale-subobjects-are-models.md)
- [Formally étale model subobjects create the neighbour relation](formally-etale-subobjects-create-neighbours.md)
- [Pullbacks of D-étale maps](pullbacks-of-d-etale-maps.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, Proposition I.17.5 and its reduction via
  Lemmas 17.2–17.3 to Corollary I.6.5. The exactness is the same explicit
  atlas/union exactness used to construct the relations in Proposition 17.4;
  polynomial expansion on the coordinate infinitesimals is Axiom $1''$.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
