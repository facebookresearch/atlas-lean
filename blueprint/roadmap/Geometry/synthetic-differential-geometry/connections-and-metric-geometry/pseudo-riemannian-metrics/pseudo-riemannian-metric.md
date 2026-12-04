# Pseudo-Riemannian metrics

Work in an arbitrary ringed topos $(\mathcal E,R)$, with $R$ a commutative $\mathbb Q$-algebra
object satisfying the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. A manifold is given locally by
formally open charts in finite-free $R$-modules, using the specified openness and cover notion.
Write $x\sim_k y$ for the $k$th neighbour relation and $M_k(x)$ for its monad; $\sim$ and $M(x)$
mean first order. No particular smooth model is chosen.

A quadratic differential form is a morphism
$g:M_{(2)}\to R$ vanishing on $M_{(1)}$. In a chart $M\subseteq V$ it has
$g(x,y)=G(x;y-x,y-x)$ for a unique symmetric bilinear $G(x;-,-)$.
It is symmetric in $x,y$ and has a unique symmetric extension to $M_{(3)}$.
The induced tangent pairing is characterized by

$$
d e\,\langle t_1,t_2\rangle_x=-\tfrac12g(t_1(d),t_2(e)).
$$

A **pseudo-Riemannian metric** requires each adjoint
$T_xM\to(T_xM)^*$ of this pairing to be an isomorphism.
A Riemannian metric further assumes that $R$ is Pythagorean: it is a
nontrivial formally real local ring and invertible sums of squares have
square roots. Each **proper** tangent vector (one with a unit coordinate
in a local basis) must have $\langle t,t\rangle_x$ invertible with a square
root. These positivity hypotheses are not imposed on a pseudo-Riemannian metric.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [The neighbour relations of a vector space](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/neighbour-relation.md) — `af_e42b0d3973db041be85533a2`
- [Tangent bundle M^D](../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-bundle.md) — `af_71bc491daaa635f4b9d9f914`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`
- [Local ring objects](../../synthetic-calculus-and-integration/local-rings-and-the-field-property/local-ring-object.md) — `af_88ba6c7e83b50382e0b0fdfa`

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §8.1, Definition 8.1.1, Propositions 8.1.2–8.1.3 and the nondegeneracy
  definition on draft pp.253–254; §9.5, Definitions 9.5.12–9.5.13. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
