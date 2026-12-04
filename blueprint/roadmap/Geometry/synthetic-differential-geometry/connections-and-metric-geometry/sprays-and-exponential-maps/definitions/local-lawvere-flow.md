# Local flows of Lawvere sprays

Work in a ringed topos; no KL or infinitesimal-linearity assumption is used to state these data.

For a Lawvere spray, a local flow is $\phi:U\to TM$, where
$U\subseteq R\times TM$ is Penon open and contains $D\times TM$, with:
1. $\phi(d,t)=S(t)(d)$ for $d\in D$;
2. if $(a,t),(b,t),(a+b,t)\in U$, then $(a,\phi(b,t))\in U$ and
   $\phi(a+b,t)=\phi(a,\phi(b,t))$;
3. if $(ab,t),(a,bt)\in U$, then $\phi(a,bt)=b\phi(ab,t)$.
Scalar multiplication on $TM=M^D$ is reparametrization. These are supplied
flow data, not an existence postulate for all sprays.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Lawvere sprays](lawvere-spray.md) — `af_9be427980888e9398091f2cc`
- [Penon-open subobjects](penon-open-subobject.md) — `af_ba867ba14ef3f188abd7e2fe`
- [Tangent bundle M^D](../../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-bundle.md) — `af_71bc491daaa635f4b9d9f914`

## Proof depends on

None.

## Sources

- M. Bunge and P. Sawyer, “On connections, geodesics and sprays in synthetic differential geometry”,
  *Cahiers* 25(3) (1984), 221–258, §4, local-flow definition, printed pp.247–248. [Published
  scan](https://www.numdam.org/article/CTGDC_1984__25_3_221_0.pdf).
