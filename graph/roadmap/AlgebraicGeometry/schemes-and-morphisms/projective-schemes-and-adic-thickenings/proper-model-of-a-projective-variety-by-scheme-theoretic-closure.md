# Proper model of a projective variety by scheme-theoretic closure

Let $K$ be a field of characteristic $0$, complete for a discrete valuation with perfect residue field of
characteristic $p$ (for instance a finite extension of $\mathbb{Q}_p$), with ring of integers $\mathcal{O}_K$. Let
$X$ be a scheme over $K$ with a closed immersion $\varphi \colon X \to \mathbb{P}^m_K$, and let $\mathcal{X}$ be the
scheme-theoretic closure, the scheme-theoretic image, of the composite of $\varphi$ with the canonical morphism
$\mathbb{P}^m_K \to \mathbb{P}^m_{\mathcal{O}_K}$. Then $\mathcal{X}$ is proper and of finite type over
$\operatorname{Spec} \mathcal{O}_K$, and $X \to \mathcal{X}$ identifies $X$ with
$\mathcal{X} \times_{\operatorname{Spec} \mathcal{O}_K} \operatorname{Spec} K$.

This node is still to be broken down.

The scheme-theoretic image $\mathcal{X}$ is a closed subscheme of $\mathbb{P}^m_{\mathcal{O}_K}$ (Mathlib's
`AlgebraicGeometry.Scheme.Hom.imageι`). A closed immersion is proper
([Closed immersions are the proper monomorphisms](../zariski-s-main-theorem/closed-immersion-iff-proper-and-mono.md);
Stacks, Lemma 29.42.6, Tag 01W5), projective space over $\mathcal{O}_K$ is proper over $\mathcal{O}_K$
(`AlgebraicGeometry.ProjSpace.isProper_π`, for the
[structure morphism of projective space over a ring](the-structure-morphism-of-projective-space-over/pi.md)), and a
composite of proper morphisms is proper (Stacks, Lemma 29.42.4, Tag 01W3; Mathlib's
`AlgebraicGeometry.IsProper.stableUnderComposition`). So $\mathcal{X}$ is proper over $\mathcal{O}_K$, and a proper
morphism is of finite type (Stacks, Definition 29.42.1, Tag 01W1). With $\mathbb{P}^m_K$ the generic fibre of
$\mathbb{P}^m_{\mathcal{O}_K}$ through the canonical morphism, the generic fibre of the scheme-theoretic closure of the
closed subscheme $X$ of $\mathbb{P}^m_K$ is $X$
([The generic fibre of the scheme theoretic closure of a closed subscheme of the generic fibre](../closed-and-open-immersions/comap-ker-subscheme-comp-pullback-fst-of.md)).

## Proof depends on

- [Is Open Immersion and is Scheme Theoretically Dominant pullback fst](../scheme-theoretic-dominance/is-open-immersion-and-is-scheme-theoreti.md),
  for the generic fibre of a flat scheme over a discrete valuation ring, as an open subscheme
- [Closed immersions are the proper monomorphisms](../zariski-s-main-theorem/closed-immersion-iff-proper-and-mono.md),
  for the properness of the closed immersion of $\mathcal{X}$ into $\mathbb{P}^m_{\mathcal{O}_K}$
- [Structure morphism of projective space over a ring](the-structure-morphism-of-projective-space-over/pi.md),
  for $\mathbb{P}^m_{\mathcal{O}_K} \to \operatorname{Spec} \mathcal{O}_K$, which is proper
  (`AlgebraicGeometry.ProjSpace.isProper_π`)
- [The generic fibre of the scheme theoretic closure of a closed subscheme of the generic fibre](../closed-and-open-immersions/comap-ker-subscheme-comp-pullback-fst-of.md),
  for the identification of $X$ with $\mathcal{X} \times_{\operatorname{Spec} \mathcal{O}_K} \operatorname{Spec} K$

## Expansion

A good expansion links pages for: the flatness over $\mathcal{O}_K$ of the scheme-theoretic image of a
$K$-scheme, its structure sheaf having no $\mathcal{O}_K$-torsion. Fontaine states the construction without
proof.

## Sources

- J.-M. Fontaine, *Formes différentielles et modules de Tate des variétés abéliennes sur les corps locaux*,
  Invent. Math. 65 (1982), 379–409, scan at the Göttinger Digitalisierungszentrum,
  <https://gdz.p.sub.uni-goettingen.de/en/id/PPN356556735_0065>: 3.3, pp. 388–389, where Fontaine observes that,
  for an embedding $\varphi$ of $X$ in a projective space $\mathbb{P}^m_K$, one may take for $\mathcal{X}$ the
  scheme-theoretic closure of the composite of $\varphi$ with the canonical map
  $\mathbb{P}^m_K \to \mathbb{P}^m_{\mathcal{O}_K}$; with §1.1, p. 381, and §3, p. 387, for $K$.
- The Stacks Project, read online at <https://stacks.math.columbia.edu> on 13 December 2026: Definition 29.42.1
  (Tag 01W1), <https://stacks.math.columbia.edu/tag/01W1>, Lemma 29.42.4 (Tag 01W3),
  <https://stacks.math.columbia.edu/tag/01W3>, and Lemma 29.42.6 (Tag 01W5),
  <https://stacks.math.columbia.edu/tag/01W5>.
