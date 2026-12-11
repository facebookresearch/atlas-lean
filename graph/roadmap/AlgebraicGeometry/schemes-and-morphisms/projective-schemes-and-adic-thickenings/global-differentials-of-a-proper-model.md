# Global differentials of a proper model

Let $K$ be a field of characteristic $0$, complete for a discrete valuation with perfect residue field of
characteristic $p$ (for instance a finite extension of $\mathbb{Q}_p$), with ring of integers $\mathcal{O}_K$. Let
$\mathcal{X}$ be a scheme proper and of finite type over $\operatorname{Spec} \mathcal{O}_K$, with generic fibre
$X = \mathcal{X} \times_{\operatorname{Spec} \mathcal{O}_K} \operatorname{Spec} K$, and let
$\Omega_{\mathcal{X}} = \Omega^1_{\mathcal{X}/\mathcal{O}_K}$ and $\Omega_X = \Omega^1_{X/K}$ be the sheaves of relative
differentials. Then $H^0(\mathcal{X}, \Omega_{\mathcal{X}})$ is a finitely generated $\mathcal{O}_K$-module, and
restriction to $X$ induces an isomorphism of $K$-vector spaces

$$K \otimes_{\mathcal{O}_K} H^0(\mathcal{X}, \Omega_{\mathcal{X}}) \cong H^0(X, \Omega_X).$$

## Depends on

- [The sheaf of relative Kähler differentials](../../../Algebra/categories-of-algebraic-structures/sheaves-of-modules/the-sheaf-of-relative-k-hler-differentials-over/kaehler.md),
  for $\Omega_{\mathcal{X}}$ and $\Omega_X$

## Proof depends on

- [Standard results of coherent cohomology on projective varieties](../../birational-geometry/standard-results-of-coherent-cohomology.md),
  its item 2: the finiteness of the cohomology of a coherent sheaf on a scheme proper over a noetherian ring, and
  flat base change, here along $\mathcal{O}_K \to K$
- [Inverse image of `Ω_{X/R}` along an open immersion (Stacks Project, Tag 01US)](../../../Algebra/categories-of-algebraic-structures/sheaves-of-modules/the-sheaf-of-relative-k-hler-differentials-under/kaehler-pullback-iso.md),
  for the restriction of $\Omega_{\mathcal{X}}$ to $X$, an open subscheme of $\mathcal{X}$ since
  $\operatorname{Spec} K$ is open in $\operatorname{Spec} \mathcal{O}_K$
- the coherence of $\Omega^1_{\mathcal{X}/\mathcal{O}_K}$ for $\mathcal{X}$ of finite type over the noetherian ring
  $\mathcal{O}_K$, and $\Omega^1_{X/\mathcal{O}_K} = \Omega^1_{X/K}$, as $K$ is a localization of $\mathcal{O}_K$

## Sources

- J.-M. Fontaine, *Formes différentielles et modules de Tate des variétés abéliennes sur les corps locaux*,
  Invent. Math. 65 (1982), 379–409, scan at the Göttinger Digitalisierungszentrum,
  <https://gdz.p.sub.uni-goettingen.de/en/id/PPN356556735_0065>: 3.3, p. 389, where Fontaine notes that by
  construction $H^0(X, \Omega_X)$ is identified with $K \otimes_{\mathcal{O}_K} H^0(\mathcal{X}, \Omega_{\mathcal{X}})$,
  for $\mathcal{X}$ proper and of finite type over $\operatorname{Spec} \mathcal{O}_K$ extending $X$; and the proof of
  Proposition 3 (i), p. 389, which uses that $H^0(\mathcal{X}, \Omega_{\mathcal{X}})$ is finitely generated; with
  §1.1, p. 381, and §3, p. 387, for $K$. Fontaine's $\Omega_{\mathcal{X}}$ is the sheaf of differentials of
  $\mathcal{X}$, whose sections pull back to $\Omega_{\mathcal{O}_K}(\mathcal{O}_{\bar K})$: the differentials
  relative to $\mathcal{O}_K$.
