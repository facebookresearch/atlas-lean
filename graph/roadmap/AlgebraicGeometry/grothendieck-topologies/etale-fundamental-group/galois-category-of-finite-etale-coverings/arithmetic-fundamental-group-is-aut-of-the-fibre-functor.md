# The arithmetic fundamental group is the automorphism group of the fibre functor

Let $X$ be a scheme and $\bar x \colon \operatorname{Spec} \Omega \to X$ a geometric point,
with $\Omega$ algebraically closed. There is an isomorphism of topological groups $e$ from the
automorphism group of the functor $F_{\bar x} \colon \mathrm{F\acute{E}t}_X \to \mathrm{FinSet}$,
with Mathlib's topology on $\operatorname{Aut}(F_{\bar x})$, onto the
[arithmetic fundamental group](../../../not-yet-classified/etale-fibre-frobenius/arithmetic-fundamental-group.md)
$\pi_1(X, \bar x)$, the automorphism group of the set-valued fibre functor, with the
[fibre automorphism topology](../../../not-yet-classified/etale-fibre-frobenius/fibre-automorphism-topology.md),
that restricts automorphisms along the inclusion of finite sets into sets: for every automorphism
$\sigma$ of $F_{\bar x}$ and every finite étale covering $Y$ of $X$, $e(\sigma)$ acts on
$F_{\bar x}(Y)$ as $\sigma$ does.

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  for connected $X$, Definition 58.6.1 (Tag 0BNC) gives $\pi_1(X, \bar x) = \operatorname{Aut}(F_{\bar x})$ with the
  profinite topology of Lemma 58.3.1 (Tag 0BMR), the topology induced by the action on the finite
  sets $F(Y)$.
- Mathlib, at the revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` that `lake-manifest.json`
  pins: `Mathlib/CategoryTheory/Galois/Topology.lean`, the topology of $\operatorname{Aut}(F)$ for a functor
  $F\colon\mathcal C\to\mathrm{FinSet}$, induced by `CategoryTheory.PreGaloisCategory.autEmbedding` into the product
  of the discrete groups $\operatorname{Aut}(F(Y))$ as $Y$ ranges over the objects of $\mathcal C$.
