# The arithmetic fundamental group is the automorphism group of the fibre functor

Let $X$ be a connected scheme and $\bar x \colon \operatorname{Spec} \Omega \to X$ a geometric point,
with $\Omega$ algebraically closed. Restricting automorphisms along the inclusion of finite sets into
sets is an isomorphism of topological groups from the automorphism group of the functor
$F_{\bar x} \colon \mathrm{F\acute{E}t}_X \to \mathrm{FinSet}$, with Mathlib's topology on
`CategoryTheory.Aut F`, onto the
[arithmetic fundamental group](../../../not-yet-classified/etale-fibre-frobenius/arithmetic-fundamental-group.md)
$\pi_1(X, \bar x)$, the automorphism group of the set-valued fibre functor, with the
[fibre automorphism topology](../../../not-yet-classified/etale-fibre-frobenius/fibre-automorphism-topology.md).
This isomorphism is compatible with the actions of the two groups on each fibre $F_{\bar x}(Y)$.

Both groups consist of the same families of permutations of the finite sets $F_{\bar x}(Y)$,
natural in $Y$, and both topologies are induced by the product of the discrete topologies on the
permutation groups of these finite sets.

## Expansion

Statement prerequisites:

- [Arithmetic Fundamental Group](../../../not-yet-classified/etale-fibre-frobenius/arithmetic-fundamental-group.md),
  for $\pi_1(X, \bar x)$
- [Fibre Automorphism Topology](../../../not-yet-classified/etale-fibre-frobenius/fibre-automorphism-topology.md),
  for its topology
- [The geometric fibre functor on finite étale coverings](geometric-fibre-functor-on-finite-etale-coverings.md),
  for $F_{\bar x}$ with values in finite sets

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Definition 58.6.1 (Tag 0BNC), $\pi_1(X, \bar x) = \operatorname{Aut}(F_{\bar x})$ with the
  profinite topology of Lemma 58.3.1 (Tag 0BMR), the topology induced by the action on the finite
  sets $F(Y)$.
- Mathlib, at the revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` that `lake-manifest.json`
  pins: `Mathlib/CategoryTheory/Galois/Topology.lean`, the topology of `Aut F` for a functor
  `F : C ⥤ FintypeCat`, induced by `CategoryTheory.PreGaloisCategory.autEmbedding` into the product
  of the discrete groups `Aut (F.obj X)`.
