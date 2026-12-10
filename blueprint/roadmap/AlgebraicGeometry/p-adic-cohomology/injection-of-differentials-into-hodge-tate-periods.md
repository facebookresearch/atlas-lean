# Global differentials of an abelian variety embed into the Hodge–Tate periods of its Tate module

Let $K$, $\bar K$, $G$, $C$, $C(1)$ and $T_p(X)$ be as on
[Hodge–Tate dimensions of the Tate module of an abelian variety](hodge-tate-dimensions-of-the-tate-module-of-an-abelian-variety.md),
for an abelian variety $X$ over the finite extension $K$ of $\mathbb{Q}_p$, and let
$\Omega_X = \Omega^1_{X/K}$. There is an injective $K$-linear map, functorial in $X$,

$$\rho^0_X \colon H^0(X, \Omega_X) \to \operatorname{Hom}_{\mathbb{Z}_p[G]}(T_p(X), C(1)).$$

This node is still to be broken down.

## Depends on

- [Abelian scheme](../abelian-varieties/abelian-schemes/abelian-scheme.md), for abelian varieties over $K$
- [Tate modules of abelian groups](../../NumberTheory/algebraic-number-theory/galois-representations/tate-modules/tate-module.md),
  for $T_p(X)$
- [Cyclotomic character and Tate twists](../../NumberTheory/algebraic-number-theory/galois-representations/cyclotomic-character-and-tate-twists.md),
  for $C(1)$

## Proof depends on

Its proof uses the inputs listed under Expansion.

## Expansion

A good expansion follows Fontaine's §3: the construction of $\rho^0_X$ (3.3–3.4) from a proper model
$\mathcal{X}$ of $X$ over $\operatorname{Spec} \mathcal{O}_K$ and the pairing
$H^0(\mathcal{X}, \Omega^1_{\mathcal{X}}) \times X(\bar K) \to \Omega = \Omega_{\mathcal{O}_K}(\mathcal{O}_{\bar K})$,
$(\omega, u) \mapsto u^*(\omega)$ (0.4), with the identification of $V_p(\Omega)$ and $C(1)$ (0.3,
Théorème 1′); and its injectivity (3.5–3.7). 3.3 refers to an embedding $X \to \mathbb{P}^m_K$
([Abelian varieties are projective](../abelian-varieties/abelian-varieties-are-projective.md)).

## Sources

- J.-M. Fontaine, *Formes différentielles et modules de Tate des variétés abéliennes sur les corps locaux*,
  Invent. Math. 65 (1982), 379–409, <https://gdz.p.sub.uni-goettingen.de/en/id/PPN356556735_0065>:
  Théorème 2′, 3.2, p. 388, which places the construction of $\rho^0_X$ in 3.3–3.4 and its injectivity in
  3.5–3.7; 0.1 and 0.3–0.4, pp. 379–380; §1.1, p. 381; §3, p. 387. Fontaine's $K$ is more general (0.1);
  this page states the case of a finite extension of $\mathbb{Q}_p$.
