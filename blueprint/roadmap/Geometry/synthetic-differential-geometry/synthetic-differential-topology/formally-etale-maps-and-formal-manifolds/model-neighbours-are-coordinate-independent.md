# Model neighbour relations are independent of coordinates

Let $\mathcal E$ be cartesian closed with finite limits, let $k$ be an external
commutative ring, and let $R$ be a commutative $k$-algebra object satisfying
Axiom $1''$. Let $U$ be an $n$-dimensional model object and fix $r\geq0$.
There is exactly one binary relation $C^U_r\rightarrowtail U\times U$ such
that, for every model embedding $c:U\rightarrowtail R^n$,

$$
C^U_r=(c\times c)^{-1}(C_{r,n}).
$$

Thus two model embeddings induce the same relation. Write $x\sim_r y$ for
this canonical relation on $U$. Existence of a model embedding is the
model-object hypothesis; no global choice of coordinates is made in the
result. There is no inverse-two or field assumption.

## Proof sketch

For two embeddings $c,c'$, a $c$-coordinate monad lifts uniquely to $U$
by Lemma I.17.2. Compose that lift with $c'$ and apply Corollary I.6.5 to
see that its values lie in the $c'$-coordinate monad. Interchanging the
embeddings proves equality of the induced subobjects, at all parameters.

## Depends on

- [Model objects](model-object.md)
- [Coordinate neighbour relations](coordinate-neighbour-relation.md)
- [The Kock–Lawvere axiom for D_k(n)](../../kock-lawvere-axiom/higher-order-infinitesimals-and-taylor-formulae/kock-lawvere-axiom-for-d-k-n.md)

## Proof depends on

- [Model embeddings create the coordinate neighbour relation](model-embeddings-create-neighbours.md)
- [Maps of coordinate monads preserve their order](maps-of-coordinate-monads.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, the coordinate-independence argument
  after Lemma I.17.2, explicitly using Corollary I.6.5. That coordinate
  theorem needs only Axiom $1''$, supplied by the section's standing general
  Weil axiom; no stronger polynomial axiom is used by this argument.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
