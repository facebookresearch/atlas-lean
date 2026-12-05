# The first neighbourhood of the unit of a group

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

Let $G$ be an internal group whose underlying object is a manifold, with
identity $e$. Use affine combinations of mutual first-order neighbours in $G$.

**Inversion.** If $x\sim e$, then $x^{-1}\sim e$ and $x^{-1}=2e-x$.

**Affine one-parameter subgroup.** If $x\sim e$, the map
$t\mapsto(1-t)e+tx$ is a homomorphism $(R,+)\to G$; its values are
mutual neighbours.

**Neighbouring products.** If $x\sim e$ and $y\sim e$, then $xy\sim e$
if and only if $x\sim y$.

**Commutator.** If $e,x,y$ are mutual neighbours, then, with
$\{x,y\}=xyx^{-1}y^{-1}$,

$$
\{x,y\}=2xy-2x-2y+3e,\qquad xy=x+y+\tfrac12\{x,y\}-\tfrac32e.
$$

If $x$ and $y$ commute this reduces to $xy=x+y-e$.

The first neighbourhood $M_1(e)$ is not in general a subgroup: in $(R,+)$ it
is $D$, which is not closed under arbitrary addition.

## Depends on

- [Group objects in a cartesian monoidal category](../../../../CategoryTheory/monoidal-categories/group-objects/group-object.md)
- [Manifolds](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)
- [The neighbour relations of a manifold](../../synthetic-differential-topology/open-inclusions-and-manifolds/neighbour-relations-of-a-manifold.md)

## Proof depends on

- [Affine combinations of mutual neighbours in a manifold](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/affine-combinations-in-a-manifold.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §6.8 (‘Infinitesimal structure of M_1(e) ⊆ G’);
  the treatment of first neighbourhood of the unit of a group.
  [Publisher](https://doi.org/10.1017/CBO9780511691690).

- Related draft pointer: Kock, [August 7, 2009 beta](https://users-math.au.dk/kock/SGM-final.pdf),
  §6.8, Theorem 6.8.1 and the preceding remarks. These are locators in that beta, not in the printed edition.
