# Affine connections are linear connections in the tangent bundle

Affine connections on $M$ correspond bijectively to linear connections on $TM$.
The forward tangent transport is

$$
(\overline P_{yx}\tau)(d)=\lambda(x,y,\tau(d)).
$$

The inverse construction is

$$
\lambda(x,y,z)=\exp_y(\overline P_{yx}(\log_x z)).
$$

Here log and exp are the first-monad constructions. Neither symmetry nor
flatness is assumed. The comparison uses the based-one-jet/linear-map theorem.

## Depends on

- [Affine connections](affine-connection.md)
- [Linear connections on internal module bundles](../bundle-connections-and-curvature/definitions/linear-bundle-connection.md)
- [Vector bundles](../../microlinearity-and-tangent-bundles/tangent-bundles/vector-bundle.md)
- [Tangent bundle M^D](../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-bundle.md)
- [The logarithm of a neighbour](../../microlinearity-and-tangent-bundles/cotangent-vectors-and-differentials/logarithm-of-a-neighbour.md)
- [Manifolds](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md)

## Proof depends on

- [Affine connections preserve the adjacent neighbour relations](supporting-results/affine-neighbour-preservation.md)
- [Reverse affine transports are inverse](supporting-results/affine-transports-are-inverse.md)
- [Tangent spaces of an n-dimensional manifold are n-dimensional vector spaces](../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-spaces-of-manifolds.md)
- [The log–exp bijection between first neighbours and tangent vectors](../../microlinearity-and-tangent-bundles/cotangent-vectors-and-differentials/log-exp-bijection.md)
- [One-jets correspond to linear maps of tangent spaces](../../microlinearity-and-tangent-bundles/cotangent-vectors-and-differentials/one-jets-and-linear-maps.md)

## Sources

- A. Kock, “Formal manifolds and synthetic theory of jet bundles”, *Cahiers de Topologie et
  Géométrie Différentielle* 21(3) (1980), 227–246, Remark 6.1, based first-monad maps and linear
  tangent maps. [Published paper](https://www.numdam.org/item/CTGDC_1980__21_3_227_0.pdf).
- A. Kock, “First neighbourhood of the diagonal, and geometric distributions”, *Universitatis
  Iagellonicae Acta Mathematica* 41 (2003), 307–318, §2, equations (3)–(4), p.312. [Published
  paper](https://tildeweb.au.dk/au76680/FNDGD.pdf).
- A. Kock, “Integration of 1-forms and connections”, *Theory and Applications of Categories* 40(11)
  (2024), 324–336, §3.2, p.331, first-monad and linear tangent groupoids. [Published
  paper](http://www.tac.mta.ca/tac/volumes/40/11/40-11.pdf).
