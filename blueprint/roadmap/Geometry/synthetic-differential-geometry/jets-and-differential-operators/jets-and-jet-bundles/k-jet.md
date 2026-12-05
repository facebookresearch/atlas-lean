# k-jets

Work in a topos $\mathcal E$ with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$, and the openness
notion with formally étale open inclusions used for Kock manifolds. Identities
are uniform in generalized elements and parameters.

For a manifold $M$, arbitrary target object $N$ and $x\in M$, a $k$-jet at
$x$ is a map $M_k(x)\to N$, with target $j(x)$. The jets form a bundle
$J^k(M,N)\to M$ with evaluation anchor $(x,j(x))$ and postcomposition in $N$.
Restriction gives $J^l(M,N)\to J^k(M,N)$ for $l\ge k$, and $J^0(M,N)=M\times N$.


## Depends on

- [Manifolds](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)
- [The neighbour relations of a vector space](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/neighbour-relation.md)
- [Relative internal Hom objects](../../../../CategoryTheory/fibered-categories-and-descent/locally-cartesian-closed-categories/relative-hom.md)
- [Dependent products along exponentiable morphisms](../../../../CategoryTheory/fibered-categories-and-descent/locally-cartesian-closed-categories/dependent-products.md)
- [The neighbour relations of a manifold](../../synthetic-differential-topology/open-inclusions-and-manifolds/neighbour-relations-of-a-manifold.md)

## Proof depends on

- [Toposes are locally cartesian closed](../../../../CategoryTheory/fibered-categories-and-descent/locally-cartesian-closed-categories/toposes-are-lccc.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §2.7 (‘Jets and jet bundles’); §7.3 (‘Bundle-theoretic differential operators’);
  the treatment of k-jets.
  [Publisher](https://doi.org/10.1017/CBO9780511691690).

- A. Kock, “Formal manifolds and synthetic theory of jet bundles”, *Cahiers de Topologie et Geometrie Differentielle* 21(3) (1980), 227–246, §2, for the formal-manifold formulation. [Published scan](https://www.numdam.org/item/CTGDC_1980__21_3_227_0.pdf).

- Related draft pointer: Kock, [August 7, 2009 beta](https://users-math.au.dk/kock/SGM-final.pdf),
  Definition 2.7.1 and Remark 7.3.1. These are locators in that beta, not in the printed edition.
