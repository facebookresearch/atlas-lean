# Connected finite étale coverings

Let $X$ be a scheme. Call an object $Y$ of $\mathrm{F\acute{E}t}_X$ connected if it is not initial
and every monomorphism $Y' \to Y$ of $\mathrm{F\acute{E}t}_X$ with $Y'$ not initial is an
isomorphism, Mathlib's `CategoryTheory.PreGaloisCategory.IsConnected`. Then:

1. An object $Y$ of $\mathrm{F\acute{E}t}_X$ is connected exactly when the scheme $Y$ is connected
   (in particular nonempty).
2. If $X$ is connected, every object $Y$ of $\mathrm{F\acute{E}t}_X$ has finitely many connected
   components, each open and closed, and is their coproduct, both as a scheme and in
   $\mathrm{F\acute{E}t}_X$.

By [Monomorphisms of finite étale coverings](monomorphisms-of-finite-etale-coverings.md) the
subobjects of $Y$ are its open and closed subschemes, which gives 1. For 2, $Y \to X$ is finite
étale, hence open, closed and with finite fibres, so over the connected $X$ every connected
component of $Y$ maps onto $X$ and meets a given fibre, which bounds their number.

## Depends on

- [Monomorphisms of finite étale coverings](monomorphisms-of-finite-etale-coverings.md), for the
  monomorphisms of $\mathrm{F\acute{E}t}_X$
- [Finite coproducts of finite étale coverings](finite-coproducts-of-finite-etale-coverings.md),
  for the coproduct of the components

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Lemma 58.5.5 (Tag 0BNB), its proof ("$Y$ is a connected object of the category
  $\textit{FÉt}_X$ … if and only if $Y$ is connected as a scheme", and $Y$ is a finite coproduct of
  its connected components both as a scheme and in the sense of Definition 58.3.6, Tag 0BMY);
  Lemma 5.7.7 (Tag 07VB), an open and closed map with a finite fibre onto a connected space has at
  most as many connected components as that fibre has points, each open and closed.
