# Degree calculus for bilinear products of jets

Work in a topos $\mathcal E$ with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$, and the openness
notion with formally étale open inclusions used for Kock manifolds. Identities
are uniform in generalized elements and parameters.

Let $M$ be a manifold, $x\in M$, and let $W_1,W_2,W_3$ be KL vector spaces.
Let $f:M_n(x)\to W_1$ and $g:M_n(x)\to W_2$, and let
$b:W_1\times W_2\to W_3$ be bilinear. For nonnegative $p,q$ with
$n\ge p+q+1$, if $f$ vanishes on $M_p(x)$ and $g$ on $M_q(x)$, then $b(f,g)$
vanishes on $M_{p+q+1}(x)$.

Choose a centred chart identifying $M_n(x)$ with $D_n(V)$, compatibly
with the lower monads. By the KL polynomial-extension property, write
$f=\sum_{i=0}^n f_{(i)}$ and $g=\sum_{j=0}^n g_{(j)}$ as sums of
homogeneous components. Uniqueness after restriction gives $f_{(i)}=0$
for $i\le p$ and $g_{(j)}=0$ for $j\le q$. Bilinearity writes the product
as a sum of terms $b(f_{(i)},g_{(j)})$ of degree $i+j\ge p+q+2$.
Every such term vanishes on $D_{p+q+1}(V)$, which proves the assertion.
The argument is uniform in the chart parameters.

## Depends on

- [k-jets](k-jet.md)
- [Manifolds](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md)
- [Module Obj](../../../../CategoryTheory/monoidal-categories/module-objects-in-cartesian-monoidal-categories/module-obj.md)

## Proof depends on

- [The neighbour relations of a manifold](../../synthetic-differential-topology/open-inclusions-and-manifolds/neighbour-relations-of-a-manifold.md)
- [Taylor expansion of maps into Kock–Lawvere vector spaces](../../synthetic-calculus-and-integration/differentials-and-the-chain-rule/taylor-expansion-in-kl-vector-spaces.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §1.4 (‘Calculus’); §1.5 (‘Affine combinations of mutual neighbour points’); §2.7 (‘Jets and jet bundles’);
  the treatment of degree calculus for bilinear products of jets.
  [Publisher](https://doi.org/10.1017/CBO9780511691690).

- Related published source: Anders Kock, *Taylor series calculus for ring objects of line type*,
  Journal of Pure and Applied Algebra 12 (1978), 271–293, §§3–5, multivariable Taylor and formal-series multiplication.
  [Published article](https://users-math.au.dk/kock/TSCROLT.pdf).
  Published Taylor-coefficient background; not a statement of the full bilinear-jet result.

- Related draft pointer: Kock, [August 7, 2009 beta](https://users-math.au.dk/kock/SGM-final.pdf),
  Corollary 1.4.4 and Propositions 1.5.5, 2.7.7. These are locators in that beta, not in the printed edition.
