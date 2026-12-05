# Homogeneous horizontal connections

Only a cartesian closed category with finite limits and a commutative scalar ring object $R$ is
required.

For any object $M$, put $TM=M^D$, where $D=\{d:d^2=0\}$.
A homogeneous horizontal connection is a section
$H:TM\times_M TM\to M^{D\times D}$ of axis restriction, with

$$
H(u,v)(d,0)=u(d),\qquad H(u,v)(0,e)=v(e),
$$

$$
H(au,v)(d,e)=H(u,v)(ad,e),\qquad H(u,av)(d,e)=H(u,v)(d,ae).
$$

Here $(au)(d)=u(ad)$. Neither symmetry nor derived additivity is part of this
raw definition, and no KL or microlinearity assumption is required to state it.

## Depends on

- [The second tangent bundle](../../microlinearity-and-tangent-bundles/iterated-tangent-bundles/second-tangent-bundle.md)
- [Tangent bundle M^D](../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-bundle.md)
- [The object D of first-order infinitesimals](../../kock-lawvere-axiom/the-kock-lawvere-axiom/first-order-infinitesimals.md)

## Proof depends on

None.

## Sources

- I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis*, Springer, 1991, §V.2,
  Definition 2.1, conditions (1)–(2), p.189. [DOI](https://doi.org/10.1007/978-1-4757-4143-8).
