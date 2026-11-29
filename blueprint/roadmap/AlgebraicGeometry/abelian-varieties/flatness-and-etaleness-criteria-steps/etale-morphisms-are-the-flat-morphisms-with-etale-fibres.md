# Étale morphisms are the flat morphisms with étale fibres

Let $f \colon X \to Y$ be a morphism of schemes locally of finite presentation. Then $f$ is étale if
and only if $f$ is flat and, for every point $y \in Y$, the fibre
$X_y \to \operatorname{Spec} \kappa(y)$ is étale.

An étale morphism is flat, and its fibres are étale as base changes. Conversely, on affine opens
$\operatorname{Spec} B \to \operatorname{Spec} A$ the fibre over a prime $\mathfrak p$ is
$\operatorname{Spec}(\kappa(\mathfrak p) \otimes_A B)$; its étaleness makes the module of
differentials $\Omega_{B/A}$, a finite $B$-module, vanish after tensoring with every
$\kappa(\mathfrak p)$, hence vanish by Nakayama's lemma, so $f$ is unramified, and a flat unramified
morphism locally of finite presentation is étale.

The page on [isogenies of abelian schemes](../isogenies-of-abelian-schemes.md) uses it for the
étaleness of multiplication by $n$, from the étaleness of its restrictions to the fibres over the
base.

## Depends on

- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-morphism-of-schemes.md), for
  étaleness
- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphism-of-schemes.md), for flatness

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>: Morphisms of Schemes, Lemma 29.37.8
  (Tag 02GM).
