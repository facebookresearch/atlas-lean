# Classical differential forms

Let $\mathcal E$ be a cartesian closed category with finite limits, $R$ a commutative ring object and
$D\subseteq R$ its first-order infinitesimals. Let $M$ be an object and $V$ an object on which the
multiplicative monoid $(R,\cdot)$ acts. A **differential $n$-form** on $M$ with values in $V$, in
the classical sense, is a law $\omega$ which to every $n$-tuple $(t_1,\dots,t_n)$ of tangent vectors
$t_i:D\to M$ with a common base point associates $\omega(t_1,\dots,t_n)\in V$, such that

- $\omega(t_1,\dots,\lambda\cdot t_i,\dots,t_n)=\lambda\cdot\omega(t_1,\dots,t_i,\dots,t_n)$ for every
  $\lambda\in R$ and $i=1,\dots,n$, where $(\lambda\cdot t)(d)=t(\lambda d)$; and
- $\omega(t_{\sigma(1)},\dots,t_{\sigma(n)})=\mathrm{sign}(\sigma)\,\omega(t_1,\dots,t_n)$ for every
  permutation $\sigma$ of $\{1,\dots,n\}$.

For a manifold $M$ and a KL vector space $W$, a classical $W$-valued $k$-form is such a law that is
$k$-linear and alternating; by the homogeneity principle, $k$-linearity may be replaced by the
homogeneity condition above.

## Depends on

- [Tangent bundle M^D](../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-bundle.md)
- [The object D of first-order infinitesimals](../../kock-lawvere-axiom/the-kock-lawvere-axiom/first-order-infinitesimals.md)
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md)
- [Manifolds and their neighbour relations](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.14, Definition 14.1, (14.1)–(14.2). [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §4.7, the definition of classical differential forms on a manifold.
  [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
