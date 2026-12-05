# The affine pentagon characterization of the Lie bracket

Work in a topos $\mathcal E$ with a commutative $\mathbb Q$-algebra object $R$
satisfying Kock's KL schemes for $D_k(V)$ and $\widetilde D(m,n)$, with the
specified openness notion and formally étale open inclusions. Manifolds use
finite-free charts. All statements are uniform in generalized elements and parameters.

Let $X,Y$ be vector fields on a manifold $M$. For $m\in M$ and
$d_1,d_2\in D$ put

$$
n=X_{d_1}(m),\quad p=Y_{d_2}(n),\quad q=X_{-d_1}(p),\quad
q'=Y_{d_2}(m),\quad r=Y_{-d_2}(q).
$$

Then $(m,q,q')$ is an infinitesimal 2-simplex and

$$ [X,Y](m,d_1d_2)=r=m-q'+q.$$

In a chart, write $X_d(z)=z+d\xi(z)$ and $Y_d(z)=z+d\eta(z)$.
With $c=d\eta(m;\xi(m))-d\xi(m;\eta(m))$, KL expansion gives
$q=m+d_2\eta(m)+d_1d_2c$, $q'=m+d_2\eta(m)$ and
$r=m+d_1d_2c$. The common factor $d_2$ gives mutual neighbouring
and the asserted canonical affine identity. The sign is the
positive commutator: first $X$, then $Y$, then $X^{-1}$, then $Y^{-1}$.
Only Proposition 4.9.1(1) is used; no full-MR strong-difference
theorem or identification of microlinearity predicates is required.

## Depends on

- [Lie bracket of vector fields](lie-bracket-of-vector-fields.md)
- [Affine combinations of mutual neighbours in a manifold](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/affine-combinations-in-a-manifold.md)
- [Manifolds](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)
- [Vector field](../vector-fields-and-infinitesimal-transformations/vector-field.md)
- [The neighbour relations of a manifold](../../synthetic-differential-topology/open-inclusions-and-manifolds/neighbour-relations-of-a-manifold.md)

## Proof depends on

- [Kock manifolds have Property W](../infinitesimally-linear-and-microlinear-objects/manifolds-have-property-w.md)
- [Tangent spaces of an n-dimensional manifold are n-dimensional vector spaces](../tangent-bundles/tangent-spaces-of-manifolds.md)
- [Directional derivative along a vector field](../directional-derivatives/directional-derivative.md)
- [The derivative of a map of the line](../../kock-lawvere-axiom/the-kock-lawvere-axiom/derivative.md)
- [Infinitesimal transformations are invertible](../vector-fields-and-infinitesimal-transformations/infinitesimal-transformations-are-invertible.md)
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §4.9 (‘Lie bracket of vector fields’);
  the treatment of affine pentagon characterization of the lie bracket.
  [Publisher](https://doi.org/10.1017/CBO9780511691690).

- Related published source: Anders Kock, *Differential forms with values in groups*,
  Bulletin of the Australian Mathematical Society 25 (1982), 357–386, §8, the coordinate computation in the proof of Lemma 8.2, printed pp.381–382.
  [Published article](https://users-math.au.dk/kock/DFVG.pdf).
  Related formal-manifold or $\operatorname{Diff}(F)$ case; uses the full Weil scheme.

- Related published source: Anders Kock, *Geometric construction of the Levi-Civita parallelism*,
  Theory and Applications of Categories 4(9) (1998), 195–207, §2, Theorem 2.2 (canonical affine combinations).
  [Published article](https://tildeweb.au.dk/au76680/GCLCP).
  Canonical affine-combination input.

- Related draft pointer: Kock, [August 7, 2009 beta](https://users-math.au.dk/kock/SGM-final.pdf),
  Proposition 4.9.1(1), (4.9.1), and the chart computation. These are locators in that beta, not in the printed edition.
