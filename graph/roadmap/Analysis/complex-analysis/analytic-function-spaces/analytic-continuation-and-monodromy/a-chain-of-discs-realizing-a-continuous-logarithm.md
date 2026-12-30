# A chain of discs realizing a continuous logarithm

Let $\gamma:[0,1]\to\mathbb C\setminus\{0\}$ and $L:[0,1]\to\mathbb C$
be continuous, with $\exp L(t)=\gamma(t)$. Write $\operatorname{Log}$ for
the principal logarithm. For $u\in[0,1]$ put

$$
D_u=\{z:|z-\gamma(u)|<|\gamma(u)|\},\qquad
F_u(z)=L(u)+\operatorname{Log}\bigl(z/\gamma(u)\bigr)\quad(z\in D_u).
$$

One can choose a partition $0=t_0<t_1<\cdots<t_n=1$ and parameters
$u_1,\ldots,u_n\in[0,1]$ such that the holomorphic logarithm branches
$(F_{u_j},D_{u_j})$ form a chain of analytic continuation along $\gamma$.
For every $t\in[t_{j-1},t_j]$ one has $\gamma(t)\in D_{u_j}$ and
$F_{u_j}(\gamma(t))=L(t)$. Consecutive branches agree on their entire
overlap, not just at the common endpoint of the two arcs.

## Depends on

- [Analytic continuation along a curve](analytic-continuation-along-a-curve.md)
- [Analytic continuation by a chain of discs](continuation-by-a-chain-of-discs.md)
- [Direct analytic continuation on overlapping discs](direct-analytic-continuation.md)
- [Branch of the complex logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/branch-of-the-complex-logarithm.md)
- [Principal logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-logarithm.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Multiplication in polar form](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/multiplication-in-polar-form.md): dividing by $\gamma(u)$ sends $D_u$ into the disc of radius one about $1$.
- [Modulus of a complex number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md): that disc lies in the open right half-plane.
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): use the slit plane on the normalized disc.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): compose with $z\mapsto z/\gamma(u)$.
- [Addition law for the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md): exponentiate the sum defining $F_u$.
- [Exponential of the principal logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/exponential-of-the-principal-logarithm.md): recover $z/\gamma(u)$.
- [When the principal logarithm inverts the exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-logarithm-of-an-exponential.md): recover $L(t)-L(u)$ when its imaginary part has absolute value less than $\pi$.
- [A path subdivision subordinate to an open cover](../../../../Topology/not-yet-classified/path-open-cover-grid/exists-subordinate-path-grid.md): subdivide the identity path on $[0,1]$ using neighborhoods where both the disc and imaginary-part conditions hold.
- [Reciprocal of the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/reciprocal-of-the-complex-exponential.md): write $\gamma(t)/\gamma(u)$ as $\exp(L(t)-L(u))$.
- [Triangle inequality for pseudometric distance](../../../../Topology/metric-spaces/triangle-inequality-for-pseudometric-distance.md): a segment between points of an open disc stays in that disc.
- [Preconnectedness of convex sets](../../several-complex-variables/zero-sets-of-holomorphic-functions/preconnectedness-of-convex-sets.md): a nonempty overlap of discs is connected.
- [Holomorphic functions are continuous](../../cauchy-theory/cauchy-riemann-equations/holomorphic-implies-continuous.md): the holomorphic branches are continuous.
- [Equality of complex exponential values](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/equality-of-complex-exponential-values.md): two logarithms of the same value differ by a multiple of $2\pi i$.
- [The complex logarithm on the universal cover of the punctured plane](../../riemann-sphere-and-multivalued-logarithm/logarithm-on-universal-cover.md): item 5: the difference of two logarithm branches is constant on a connected open overlap.

## Expansion

Formalize the subdivision with these prescribed radii, allowing the path to
visit the same point with different values of $L$ on different arcs.

## Sources

Derived here from the principal logarithm identities and the path subdivision theorem.
