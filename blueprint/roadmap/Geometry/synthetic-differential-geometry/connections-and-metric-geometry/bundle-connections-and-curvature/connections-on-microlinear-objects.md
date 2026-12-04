# Connections on microlinear objects

Work in a cartesian closed category with finite limits and a commutative ring object $R$.

For any object $M$, put $TM=M^D$, where $D=\{d:d^2=0\}$.
A homogeneous horizontal connection is a section
$H:TM\times_M TM\to M^{D\times D}$ of axis restriction, with
$$H(u,v)(d,0)=u(d),\qquad H(u,v)(0,e)=v(e),$$
$$H(au,v)(d,e)=H(u,v)(ad,e),\qquad H(u,av)(d,e)=H(u,v)(d,ae).$$
Here $(au)(d)=u(ad)$. Neither symmetry nor derived additivity is part of this
raw definition, and no KL or microlinearity assumption is required to state it.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [The second tangent bundle](../../microlinearity-and-tangent-bundles/iterated-tangent-bundles/second-tangent-bundle.md) — `af_89c944a7c539ae605b9679e8`
- [Tangent bundle M^D](../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-bundle.md) — `af_71bc491daaa635f4b9d9f914`
- [The object D of first-order infinitesimals](../../kock-lawvere-axiom/the-kock-lawvere-axiom/first-order-infinitesimals.md) — `af_b38d74dccb6e5a8d6b475f62`

## Proof depends on

None.

## Sources

- I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis*, Springer, 1991, §V.2,
  Definition 2.1, conditions (1)–(2). [DOI](https://doi.org/10.1007/978-1-4757-4143-8).
