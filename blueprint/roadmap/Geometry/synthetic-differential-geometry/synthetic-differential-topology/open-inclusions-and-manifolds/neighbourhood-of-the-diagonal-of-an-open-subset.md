# The neighbourhood of the diagonal of an open subset of a vector space

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$, regarded as a
$\mathbb Q$-algebra object, and fix an étaleness notion contained in the class of formally étale maps.
Let $V$ be an $n$-dimensional vector space, $M\subseteq V$ an open subobject and $k\geq1$, and let
$M_{(k)}=\{(x,y)\in M\times M\mid y-x\in D_k(V)\}$. Then

$$
M_{(k)}\xrightarrow{\ \cong\ }M\times D_k(V),\qquad (x,y)\mapsto(x,y-x),
$$

is an isomorphism over $M$, the first projection of $M_{(k)}$ corresponding to the projection of
$M\times D_k(V)$; it identifies $\{y\in M\mid y-x\in D_k(V)\}$ with $\{x\}\times D_k(V)$.

## Depends on

- [Étaleness notions and open inclusions](etaleness-notion.md)
- [The neighbour relations of a vector space](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/neighbour-relation.md)
- [Infinitesimal spaces of a finite-dimensional vector space](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/infinitesimal-spaces-of-a-vector-space.md)

## Proof depends on

- [Open subobjects of a vector space are stable under the neighbour relations](opens-are-formally-open.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §2.1, (2.1.1) and the identification of the monads following it. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
