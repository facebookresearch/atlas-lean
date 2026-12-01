# Finite limits of finite étale coverings

Let $X$ be a scheme and $\mathrm{F\acute{E}t}_X$ the category of finite étale morphisms $Y \to X$,
with $X$-morphisms. Then $\mathrm{F\acute{E}t}_X$ has a terminal object, the identity $X \to X$, and
fibre products: for morphisms $Y \to Z$ and $Y' \to Z$ of $\mathrm{F\acute{E}t}_X$, the fibre
product $Y \times_Z Y'$ of schemes, with its morphism to $X$, is finite étale over $X$ and is their
fibre product in $\mathrm{F\acute{E}t}_X$. Hence $\mathrm{F\acute{E}t}_X$ has all finite limits, and
the inclusion of $\mathrm{F\acute{E}t}_X$ into the category of schemes over $X$ preserves them.

Finite étale morphisms contain the identities and are stable under composition and base change, so
the fibre product of schemes over $X$ stays in $\mathrm{F\acute{E}t}_X$.

## Depends on

- [Finite Étale Over](../../../not-yet-classified/etale-fibre-frobenius/finite-etale-over.md), for
  the category $\mathrm{F\acute{E}t}_X$
- [Étale morphisms of schemes](../../../schemes-and-morphisms/etale-morphism-of-schemes.md), for
  étale morphisms

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Lemma 58.5.2 (Tag 0BN9), the finite limits and their proof, and Remark 58.5.3 (Tag 0BNA), item 2
  (the functor to schemes over $X$ commutes with finite limits).
- Mathlib, at the revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` that `lake-manifest.json`
  pins: `CategoryTheory.MorphismProperty.Over.hasFiniteLimits`, in
  `Mathlib/CategoryTheory/Limits/MorphismProperty.lean`, finite limits in `P.Over ⊤ X` for a
  multiplicative morphism property `P` stable under base change and with the
  `HasOfPostcompProperty` of `P` (a reference: it applies to $\mathrm{F\acute{E}t}_X$ once these
  properties of finite étale morphisms are supplied).
