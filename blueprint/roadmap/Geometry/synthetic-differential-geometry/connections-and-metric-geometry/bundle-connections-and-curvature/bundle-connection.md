# Bundle connections

Work in a category with finite limits. For linear connections also fix a commutative ring object
$R$. Neither the neighbour-graph definition nor the flatness identity needs a KL axiom or a manifold
hypothesis.

Let $M_{(1)}\hookrightarrow M\times M$ be a reflexive symmetric neighbour
relation and let $\pi:E\to M$ be any morphism. A **bundle connection** is a
morphism on the pullback of $E$ along the first projection of $M_{(1)}$, with
values over its second projection. In generalized elements it is a family

$$
P_{yx}:E_x\longrightarrow E_y\quad(x\sim y),\qquad
P_{xx}=\mathrm{id}_{E_x}.
$$

This is an action of the reflexive neighbour graph, not an assumed action of
a groupoid. For a bundle of $R$-modules, a **linear connection** further
requires every $P_{yx}$ to be $R$-linear. Flatness is the identity
$P_{zx}=P_{zy}\circ P_{yx}$ for every mutual-neighbour triple $(x,y,z)$.

The general definition does not impose $P_{xy}P_{yx}=\mathrm{id}$ or that
transported points be neighbours in the total space. Such properties are
proved in suitable SDG bundles or imposed separately when used.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [The neighbour relations of a vector space](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/neighbour-relation.md) — `af_e42b0d3973db041be85533a2`

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §2.5, (2.5.1)–(2.5.4), Remark 2.5.1 and the linearity definition. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
