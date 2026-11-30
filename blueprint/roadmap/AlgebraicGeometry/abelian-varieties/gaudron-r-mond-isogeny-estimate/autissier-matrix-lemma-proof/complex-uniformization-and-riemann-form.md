# Complex uniformization, Riemann form and injectivity diameter

Let $A$ be a complex [abelian variety](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md)
of dimension $g \ge 1$. Put $T_A = \Gamma(A; \Omega_{A/\mathbb{C}})^\vee$, the tangent space at the
origin, and let $\Gamma_A$ be the lattice of periods of $A$, so that $A(\mathbb{C}) \simeq T_A /
\Gamma_A$ as analytic groups. A [polarization](../../polarization.md) $L \colon A \to A^\vee$, with
$A^\vee$ the [dual abelian variety](../../dual-abelian-variety.md), induces a Riemann form $H_L$ on
$T_A$: a hermitian form with $\operatorname{Im} H_L(\gamma; \delta) \in \mathbb{Z}$ for all
$(\gamma; \delta) \in \Gamma_A^2$. The **injectivity diameter** of $L$ is the real number

$$\rho(A; L) = \min_{\gamma \in \Gamma_A \setminus \{0\}} \sqrt{H_L(\gamma; \gamma)},$$

the first minimum of $\Gamma_A$ for the norm of $H_L$.

When $L$ is principal there is a symmetric complex $g \times g$ matrix $\Omega$ with positive
definite imaginary part, reduced in the sense of Siegel (Igusa, *Theta functions*, §V.4), with
$A(\mathbb{C}) \simeq \mathbb{C}^g / (\mathbb{Z}^g + \Omega \mathbb{Z}^g)$ and $L$ induced by the
divisor $\Theta = \operatorname{div}(\theta_\Omega)$ of the theta function $\theta_\Omega(z) =
\sum_{n \in \mathbb{Z}^g} \exp(i \pi\, {}^t n \Omega n + 2 i \pi\, {}^t n z)$. Identifying $T_A$
with $\mathbb{C}^g$ and $\Gamma_A$ with $\mathbb{Z}^g + \Omega \mathbb{Z}^g$, the Riemann form is
$H_L(\gamma; \gamma) = {}^t \bar\gamma\, Y^{-1} \gamma$ with $Y = \operatorname{Im} \Omega$.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the tangent space, the exponential map and the lattice of periods of a complex abelian variety,
  with the analytic isomorphism $A(\mathbb{C}) \simeq T_A / \Gamma_A$;
- the Riemann form of a polarization and its integrality on $\Gamma_A$ (Autissier refers to C.
  Birkenhake and H. Lange, *Complex abelian varieties*, second edition, Grundlehren der math.
  Wissenschaften 302 (2004), in his references);
- the existence of a period matrix $\Omega$ reduced in the sense of Siegel for a principally
  polarized complex abelian variety, with $L$ induced by $\operatorname{div}(\theta_\Omega)$, and
  the formula $H_L(\gamma; \gamma) = {}^t \bar\gamma\, Y^{-1} \gamma$ in these coordinates
  (Autissier, p. 5, refers to Igusa, §V.4, and uses the formula in the proof of Lemme 3.2,
  p. 6).

The Lean library has the Siegel upper half space, Siegel's fundamental domain and the Riemann form
$H_\tau$ of $\mathbb{C}^g / (\mathbb{Z}^g + \tau \mathbb{Z}^g)$, as `Siegel.upperHalfSpace`,
`Siegel.fundamentalDomain` and `Siegel.riemannForm`, with no pages yet; the coordinate steps get
dependency links once those pages are written.

## Depends on

- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for complex
  abelian varieties
- [Polarization](../../polarization.md)
- [Dual abelian variety](../../dual-abelian-variety.md), for $A^\vee$

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: the injectivity diameter, p. 1; §3.1, Définition, p. 4;
  §3.2, the Siegel space, the theta function and the reduced period matrix, p. 5; the proof of
  Lemme 3.2, p. 6; the reference to Birkenhake and Lange, p. 6. The published version, Math. Z.
  273 (2013), 355–361, <https://doi.org/10.1007/s00209-012-1008-x>, was not read.
