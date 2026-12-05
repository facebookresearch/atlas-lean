# Tangent subtraction by affine combinations

Work in a topos $\mathcal E$ with a commutative $\mathbb Q$-algebra object $R$
satisfying Kock's KL schemes for $D_k(V)$ and $\widetilde D(m,n)$, with the
specified openness notion and formally étale open inclusions. Manifolds use
finite-free charts. All statements are uniform in generalized elements and parameters.

For tangent vectors $u,v\in T_mM$ and every common $d\in D$,
the three points $m,u(d),v(d)$ are mutual neighbours and

$$ (u-v)(d)=u(d)-v(d)+m.$$

The right side is the canonical affine combination with coefficients
$1,-1,1$. In a chart $u(d)=m+da$ and $v(d)=m+db$, so it is
$m+d(a-b)$. The tangent-module operations give the left side.
Chart independence follows from preservation of affine combinations
of mutual neighbours. This is tangent subtraction, not arbitrary
subtraction of points of a manifold.

## Depends on

- [Tangent spaces of an infinitesimally linear object are modules](tangent-spaces-are-modules.md)
- [Affine combinations of mutual neighbours in a manifold](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/affine-combinations-in-a-manifold.md)
- [Manifolds](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)
- [The neighbour relations of a manifold](../../synthetic-differential-topology/open-inclusions-and-manifolds/neighbour-relations-of-a-manifold.md)

## Proof depends on

- [Tangent spaces of an n-dimensional manifold are n-dimensional vector spaces](tangent-spaces-of-manifolds.md)
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §4.2 (‘Addition of tangent vectors’); §5.4 (‘Lie derivative’);
  the treatment of tangent subtraction by affine combinations.
  [Publisher](https://doi.org/10.1017/CBO9780511691690).

- Related published source: Anders Kock, *Geometric construction of the Levi-Civita parallelism*,
  Theory and Applications of Categories 4(9) (1998), 195–207, §2, Theorem 2.2 (canonical affine combinations).
  [Published article](https://tildeweb.au.dk/au76680/GCLCP).
  Canonical affine-combination input.

- Related published source: Anders Kock, *Synthetic Differential Geometry, second edition*,
  LMS Lecture Note Series 333, Cambridge University Press (2006), §I.7, Proposition 7.3, principal-part coordinates for tangent addition.
  [Source](https://tildeweb.au.dk/au76680/sdg99.pdf).
  Tangent-module principal-part input.

- Related draft pointer: Kock, [August 7, 2009 beta](https://users-math.au.dk/kock/SGM-final.pdf),
  §4.2, (4.2.4), and its use in Proposition 5.4.2. These are locators in that beta, not in the printed edition.
