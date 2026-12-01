# Finite coproducts of finite étale coverings

Let $X$ be a scheme. The category $\mathrm{F\acute{E}t}_X$ of finite étale morphisms $Y \to X$ has
finite coproducts: the coproduct of $Y_1 \to X, \dots, Y_n \to X$ is the disjoint union
$Y_1 \sqcup \dots \sqcup Y_n \to X$, which is finite étale, and the empty coproduct, the initial
object, is the empty scheme. The functors from $\mathrm{F\acute{E}t}_X$ to schemes and to schemes
over $X$ preserve these coproducts.

## Depends on

- [Finite Étale Over](../../../not-yet-classified/etale-fibre-frobenius/finite-etale-over.md), for
  the category $\mathrm{F\acute{E}t}_X$

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Lemma 58.5.2 (Tag 0BN9), its proof ("Finite coproducts are given by disjoint unions (the empty
  coproduct is the empty scheme)"), and Remark 58.5.3 (Tag 0BNA), item 1.
- Mathlib, at the revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` that `lake-manifest.json`
  pins: `AlgebraicGeometry.instHasFiniteCoproductsOverSchemeTopMorphismProperty`, in
  `Mathlib/AlgebraicGeometry/LimitsOver.lean`, finite coproducts in `P.Over ⊤ S` for a morphism
  property `P` local at the source (a reference: finite étale morphisms are not local at the
  source, so it does not apply directly).
