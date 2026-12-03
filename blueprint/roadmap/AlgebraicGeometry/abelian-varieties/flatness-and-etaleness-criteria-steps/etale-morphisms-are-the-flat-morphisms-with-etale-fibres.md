# Étale morphisms are the flat morphisms with étale fibres

Let $f \colon X \to Y$ be a morphism of schemes locally of finite presentation. Then $f$ is étale if
and only if $f$ is flat and, for every point $y \in Y$, the fibre
$X_y \to \operatorname{Spec} \kappa(y)$ is étale.

**Proof sketch.** An étale morphism is flat, and its fibres are étale as base changes. Conversely, on affine opens
$\operatorname{Spec} B \to \operatorname{Spec} A$ the fibre over a prime $\mathfrak p$ is
$\operatorname{Spec}(\kappa(\mathfrak p) \otimes_A B)$; its étaleness makes the module of
differentials $\Omega_{B/A}$, a finite $B$-module, vanish after tensoring with every
$\kappa(\mathfrak p)$, hence vanish by Nakayama's lemma, so $f$ is unramified, and a flat unramified
morphism locally of finite presentation is étale.

## Depends on

- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-morphism-of-schemes.md), for
  étaleness
- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphism-of-schemes.md), for flatness

## Proof depends on

- [Nakayama's lemma for finitely generated submodules](../../../RingTheory/local-rings/nakayama-lemma.md),
  for the vanishing of the differentials

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Morphisms of Schemes, Lemma 29.37.8 (Tag 02GM), for "if"; Lemma 29.37.12 (Tag 02GS), that an étale morphism is flat, and the second
  part of Lemma 29.37.7 (Tag 02GL), on the fibres of étale morphisms, with its first part, which
  identifies them as étale schemes over the residue fields, for "only if".
