# Coefficients of a closed form are holomorphic in the unused barred directions

Let $P\subset\mathbb C^n$ be a polydisc with finite positive radii. Let $\eta$ be a smooth $(p,q)$-form on $P$, with $0\le p\le n$, $1\le q\le n$ and $\bar\partial\eta=0$. Suppose only the first $k$ barred coordinate differentials occur, for some $0\le k\le n$. Thus in the standard coordinate expansion

$$\eta=\sum_{I,J}a_{I,J}\,dz_I\wedge d\bar z_J$$

$I$ and $J$ are increasing lists of lengths $p$ and $q$, respectively, and every displayed $J$ lies in $\{1,\ldots,k\}$. Here $dz_I$ and $d\bar z_J$ denote the wedges in list order. There is no corresponding restriction on $I$.

For each coefficient and each $\ell>k$ one has $\partial a_{I,J}/\partial\bar z_\ell=0$ on $P$. Fixing the first $k$ coordinates therefore leaves a holomorphic function of $(z_{k+1},\ldots,z_n)$. In particular, splitting off $d\bar z_k$ when $k\ge1$ preserves this property for the coefficients of both pieces. If $q>k$ there are no allowed $J$ and the form is zero; if $k=n$ there is no later coordinate to test.

## Depends on

- [Dolbeault complex and cohomology](../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/dolbeault-complex-and-cohomology.md): use the type decomposition of smooth complex forms: $\bar\partial$ is the $(p,q+1)$ component of the exterior derivative on a $(p,q)$-form. Closedness here means $\bar\partial\eta=0$, not necessarily $d\eta=0$.
- [Coordinate Wedge](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/differential-forms-up-to-a-smooth-boundary/coordinate-wedge.md): the order of the unbarred and barred coordinate covectors fixes the signs of the coefficients.
- [Bar Deriv Along](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md): $\partial/\partial\bar z_\ell$ is the Wirtinger derivative along the $\ell$-th standard basis vector $e_\ell$ of $\mathbb C^n$.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the polydisc is a product of open discs; fixing the first coordinates leaves the product of the other discs.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): all coefficient functions are smooth in the underlying real variables.

## Proof depends on

- [Evaluating an exterior derivative on fixed vectors](../../../calculus-in-normed-spaces/exterior-derivative-on-fixed-vectors.md): the coordinate covectors are constant, so only the coefficient is differentiated. The part of $d\eta$ with one more barred factor is the sum of $(\partial a_{I,J}/\partial\bar z_j)\,d\bar z_j\wedge dz_I\wedge d\bar z_J$ over $j,I,J$.
- [Coordinate Wedge](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/differential-forms-up-to-a-smooth-boundary/coordinate-wedge.md): fix $I,J$ and $\ell>k$. In the coefficient with unbarred list $I$ and barred list $J\cup\{\ell\}$, only the term with $j=\ell$ can contribute: every other candidate would have required $d\bar z_\ell$ in the original form. Moving the new barred factor to the end crosses $p+q$ factors, so the coefficient is $(-1)^{p+q}\partial a_{I,J}/\partial\bar z_\ell$. Evaluation on the matching dual coordinate vectors picks out this ordered wedge coefficient, which must vanish. Splitting off $d\bar z_k$ only selects and reorders terms with fixed signs.
- [Bar Deriv Along](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md): write $D$ for the real differential of one coefficient and $e_\ell$ for the real unit vector in coordinate $\ell$. The vanishing just proved says $D(e_\ell)+iD(i e_\ell)=0$; hence $D(i e_\ell)=iD(e_\ell)$ for each later coordinate.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): by real linearity the restriction of $D$ to the block of later coordinates commutes with multiplication by $i$. It is therefore complex linear. The same real Fréchet remainder restricted to that block is little-$o$ of the increment norm, giving joint complex differentiability there.

## Related topics

- [The `∂̄`-Poincaré lemma on polydiscs](../exists-cont-diff-on-bar-deriv-along-sing.md): the polydisc primitive theorem here treats a closed $(0,1)$-form on concentric sup-norm balls. Its conclusion is a primitive, not the coefficient statement for arbitrary bidegree.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=143), v4.5 (December 9, 2026), §4.4, proof of Lemma 4.4.7, printed p. 143. The proof asserts holomorphy in the later variables for the coefficients of the two pieces after splitting off the last barred differential; the verification is posed as an exercise in Exercise 4.4.14 on that page. The coordinate ordering and the formula for the barred exterior derivative are [Definition 4.4.1, p. 138](https://www.jirka.org/scv/scv.pdf#page=138).
