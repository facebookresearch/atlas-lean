# Kock manifolds have Property W

Work in a topos $\mathcal E$ with a commutative $\mathbb Q$-algebra object $R$
satisfying Kock's KL schemes for $D_k(V)$ and $\widetilde D(m,n)$, with the
specified openness notion and formally étale open inclusions. Manifolds use
finite-free charts. All statements are uniform in generalized elements and parameters.

Every manifold $M$ has Property W (the ML2 instance): for a parameterwise
map $u:D\times D\to M$ constant with value $x$ on the two axes, there is
a unique $v:D\to M$ with

$$u(d_1,d_2)=v(d_1d_2),\qquad v(0)=x.$$

In a chart, iterated first-order KL expansion has the form
$u(d_1,d_2)=x+d_1d_2a$, since the axis conditions remove the two
first-degree terms. Then $v(d)=x+da$; KL uniqueness makes this
independent of the chart and compatible with parameter substitution.
Formal openness keeps the infinitesimal families in the chart.

This is only the indicated ML2 instance. Manifold infinitesimal
linearity is the ML1 tangent-space preservation property. Neither assertion
identifies Kock's schemes with full Weil or MR microlinearity, or
assumes the generalized KL scheme for all polynomial loci.

## Depends on

- [Manifolds](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md)
- [Property W](property-w.md)

## Proof depends on

- [Open subobjects of a vector space are stable under the neighbour relations](../../synthetic-differential-topology/open-inclusions-and-manifolds/opens-are-formally-open.md)
- [Finite limits and exponentials of objects with Property W](closure-of-objects-with-property-w.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §A.4 (‘Microlinearity’);
  the treatment of kock manifolds have property w.
  [Publisher](https://doi.org/10.1017/CBO9780511691690).

- Related published source: Anders Kock, *Formal manifolds and synthetic theory of jet bundles*,
  Cahiers de Topologie et Géométrie Différentielle 21(3) (1980), 227–246, §§2–3, section jets and general groupoids.
  [Published article](https://tildeweb.au.dk/au76680/FMSTJB.pdf).
  Related formal-manifold construction; its charts are $D_\infty$ with full Weil KL.

- Related draft pointer: Kock, [August 7, 2009 beta](https://users-math.au.dk/kock/SGM-final.pdf),
  §9.4, ML2 and the distinction from full microlinearity. These are locators in that beta, not in the printed edition.
