# Integral points of a proper model

Let $K$ be a field of characteristic $0$, complete for a discrete valuation with perfect residue field of
characteristic $p$ (for instance a finite extension of $\mathbb{Q}_p$), with ring of integers $\mathcal{O}_K$, let $\bar K$ be an algebraic closure of $K$ and $\mathcal{O}_{\bar K}$ the integral closure of $\mathcal{O}_K$ in
$\bar K$. Let $\mathcal{X}$ be a scheme proper and of finite type over
$\operatorname{Spec} \mathcal{O}_K$, with generic fibre
$X = \mathcal{X} \times_{\operatorname{Spec} \mathcal{O}_K} \operatorname{Spec} K$. Then restriction along
$\operatorname{Spec} \bar K \to \operatorname{Spec} \mathcal{O}_{\bar K}$ is a bijection from the set
$\mathcal{X}(\mathcal{O}_{\bar K})$ of $\mathcal{O}_K$-morphisms
$\operatorname{Spec} \mathcal{O}_{\bar K} \to \mathcal{X}$ onto the set $X(\bar K)$ of $K$-morphisms
$\operatorname{Spec} \bar K \to X$.

## Proof depends on

- the valuative criterion of properness, which Mathlib states as
  `AlgebraicGeometry.IsProper.eq_valuativeCriterion`, applied to the valuation ring $\mathcal{O}_{\bar K}$ of $\bar K$
  (Mathlib's `ValuationRing.of_integers`)

## Sources

- J.-M. Fontaine, *Formes différentielles et modules de Tate des variétés abéliennes sur les corps locaux*,
  Invent. Math. 65 (1982), 379–409, scan at the Göttinger Digitalisierungszentrum,
  <https://gdz.p.sub.uni-goettingen.de/en/id/PPN356556735_0065>: 3.3, p. 389, where Fontaine notes that by
  construction $\mathcal{X}(\mathcal{O}_{\bar K})$ is identified with $X(\bar K)$, for $\mathcal{X}$ a scheme proper
  and of finite type over $\operatorname{Spec} \mathcal{O}_K$ extending $X$ as in 3.3, pp. 388–389; with §1.1,
  p. 381, and §3, p. 387, for $K$. Fontaine states the identification without proof.
