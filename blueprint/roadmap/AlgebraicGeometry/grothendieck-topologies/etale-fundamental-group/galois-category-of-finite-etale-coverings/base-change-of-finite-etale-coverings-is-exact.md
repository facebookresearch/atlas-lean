# Base change of finite étale coverings is exact

Let $g \colon X' \to X$ be a morphism of schemes. The base change functor
$\mathrm{F\acute{E}t}_X \to \mathrm{F\acute{E}t}_{X'}$, $Y \mapsto Y \times_X X'$, preserves finite
limits and finite colimits.

Base change commutes with the terminal object and with fibre products, and with finite coproducts
and the coequalizers of
[Finite colimits of finite étale coverings](finite-colimits-of-finite-etale-coverings.md), which are
computed étale-locally on finite index sets.

## Depends on

- [Finite limits of finite étale coverings](finite-limits-of-finite-etale-coverings.md), for the
  finite limits
- [Finite colimits of finite étale coverings](finite-colimits-of-finite-etale-coverings.md), for
  the finite colimits

## Proof depends on

- [Finite étale coverings are étale-locally split](finite-etale-coverings-are-etale-locally-split.md),
  for the compatibility of coequalizers with base change

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Lemma 58.5.2 (Tag 0BN9), "for any morphism $X' \to X$ the base change functor
  $\textit{FÉt}_X \to \textit{FÉt}_{X'}$ is exact", and its proof.
