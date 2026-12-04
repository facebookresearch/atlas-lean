# Affine connections

Let $\mathcal E$ have finite limits. The basic definition below uses a specified reflexive symmetric
neighbour relation. Its manifold consequences are in the ringed-topos SDG setting with formally open
charts.

Given a reflexive symmetric neighbour subobject
$M_{(1)}\hookrightarrow M\times M$, put
$M_{[2]}=\{(x,y,z):x\sim y,\ x\sim z\}$, the object of infinitesimal
2-whiskers. An **affine connection** is a morphism
$\lambda:M_{[2]}\to M$ satisfying

$$
\lambda(x,x,z)=z,\qquad \lambda(x,y,x)=y.
$$

Symmetry in $y,z$ is not part of this definition. The definition uses only
finite limits and the specified neighbour relation.

For a manifold over a commutative $\mathbb Q$-algebra object $R$ satisfying the
KL axioms for $D_k(V)$ and $\widetilde D(m,n)$, in any formally open chart
$M\subseteq V$ there is a unique map $\Gamma:M\times V\times V\to V$,
$R$-bilinear in its last two variables, with

$$
\lambda(x,y,z)=y-x+z+\Gamma(x;y-x,z-x).
$$

Here $V$ is finite-free and the neighbour relation is the chartwise SDG
relation. These hypotheses imply that the fourth point is a first neighbour
of both $y$ and $z$. They are additional to the finite-limit definition.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [The neighbour relations of a vector space](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/neighbour-relation.md) — `af_e42b0d3973db041be85533a2`
- [Maps preserve affine combinations of mutual neighbours](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/affine-combinations-of-neighbours.md) — `af_0001b9d2f9700331fa6cca83`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §2.3, (2.3.1)–(2.3.2), (2.3.12), Proposition 2.3.2. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
