# Formally étale model subobjects create the neighbour relation

Let $\mathcal E$ be cartesian closed with finite limits, let $k$ be an external
commutative ring, and let $R$ be a commutative $k$-algebra object satisfying
Axiom $1''$. If $p:V\rightarrowtail U$ is monic formally étale and $U,V$
are $n$-dimensional model objects, then for every $r\geq0$, $p$ creates the
canonical model neighbour relation:

$$
\begin{array}{ccc}
C^V_r&\xrightarrow{p\times p}&C^U_r\\
p_1\downarrow&&\downarrow p_1\\
V&\xrightarrow{p}&U
\end{array}
$$

is a pullback. Here $C^U_r,C^V_r$ are the coordinate-independent relations
on model objects. No inverse of $2$ is assumed.

## Proof sketch

Choose a model embedding $c:U\rightarrowtail R^n$; its composite with $p$
is a model embedding of $V$. Both $c$ and $cp$ create the coordinate
relation by Lemma I.17.2. Pullback pasting and coordinate independence give
the displayed square for $p$.

## Depends on

- [Model objects](model-object.md)
- [Formally open subobjects](formally-open-subobject.md)
- [Creation of a binary relation by a map](relation-creation.md)
- [Model neighbour relations are independent of coordinates](model-neighbours-are-coordinate-independent.md)
- [The Kock–Lawvere axiom for D_k(n)](../../kock-lawvere-axiom/higher-order-infinitesimals-and-taylor-formulae/kock-lawvere-axiom-for-d-k-n.md)

## Proof depends on

- [Model neighbour relations are independent of coordinates](model-neighbours-are-coordinate-independent.md)
- [Formally étale subobjects of model objects are model objects](formally-etale-subobjects-are-models.md)
- [Model embeddings create the coordinate neighbour relation](model-embeddings-create-neighbours.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, Lemma I.17.3, its relation-creation
  assertion, with Lemma I.17.2 and the coordinate-independence remark.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
