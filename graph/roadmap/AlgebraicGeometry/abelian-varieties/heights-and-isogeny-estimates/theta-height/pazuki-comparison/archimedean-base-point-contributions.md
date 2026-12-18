# Contribution of the archimedean places at the base points

Let $A$, $L$, $r$, $K$, the [Moret-Bailly model](../moret-bailly-models/moret-bailly-model.md)
$\pi \colon \mathcal{A} \to \operatorname{Spec} \mathcal{O}_K$ with $\overline{\mathcal{L}}$, and
$\overline{\mathcal{F}} = (\pi_* \overline{\mathcal{L}})^{\Gamma}$ be as for the
[heights through the theta embedding](heights-through-the-theta-embedding.md). Let $P \in
\mathcal{A}(\mathcal{O}_K)$ and $\sigma \colon K \to \mathbb{C}$ an embedding, let $\tau_\sigma$ be a
point of the Siegel upper half space $\mathfrak{S}_g$, the symmetric $g \times g$ complex matrices
whose imaginary part is positive definite, with an
isomorphism of principally polarized complex abelian varieties

$$\mathcal{A}_\sigma(\mathbb{C}) \cong \mathbb{C}^g / (\mathbb{Z}^g + \tau_\sigma \mathbb{Z}^g),$$

and let $z \in \mathbb{C}^g$ be such that $[z]$ is the image of $P_\sigma$. Then the
[archimedean base-point multiplicity](base-point-multiplicities.md) is

$$\beta_\sigma(\overline{\mathcal{L}}^{\otimes r^2}, \overline{\mathcal{F}}, P) = -\frac{1}{2}
\log \Bigl( 2^{g/2} \sum_{e \in \mathcal{Z}_r(\tau_\sigma)} \lVert \theta \rVert^2(\tau_\sigma, rz +
e) \Bigr),$$

where $\mathcal{Z}_r(\tau_\sigma) = \frac{1}{r}(\mathbb{Z}^g + \tau_\sigma \mathbb{Z}^g) /
(\mathbb{Z}^g + \tau_\sigma \mathbb{Z}^g)$, a set of $r^{2g}$ classes, and $\lVert \theta \rVert$
is the norm of the theta function: for $\tau \in \mathfrak{S}_g$ with $Y = \operatorname{Im} \tau$
and $z \in \mathbb{C}^g$ with $y = \operatorname{Im} z$,

$$\lVert \theta \rVert(\tau, z) = \det(Y)^{1/4} \exp\bigl( -\pi \, {}^t y \, Y^{-1} y \bigr) \,
|\vartheta(z; \tau)|,$$

with $\vartheta(z; \tau)$ the
[Riemann theta function](../../../../algebraic-curves/javanpeykar-s-bound-for-belyi-curves/arakelov-invariants/riemann-theta.md)
(Pazuki's $\theta(\tau, z)$); the terms do not depend
on the representatives $e$, since $\lVert \theta \rVert(\tau, \cdot)$ is invariant under translation
by $\mathbb{Z}^g + \tau \mathbb{Z}^g$.

## Expansion

This node is still to be broken down. Pazuki states the formula without proof, as an expression of
the archimedean counterparts of the $\beta_{\mathfrak{p}}$ in terms of classical theta functions,
and, just before his Lemma 5.4, compares it with J.-B. Bost, *Périodes et isogénies des variétés
abéliennes sur les corps de nombres (d'après D. Masser et G. Wüstholz)*, Séminaire Bourbaki, exposé
795, Astérisque 237 (1996), Appendix C. A good expansion states and links:

- the $L^2$ metric of $\pi_* \overline{\mathcal{L}}$ at $\sigma$ in terms of the theta function, for
  the normalized Haar measure on $\mathbb{C}^g / (\mathbb{Z}^g + \tau_\sigma \mathbb{Z}^g)$;
- an orthonormal basis of $\overline{\mathcal{F}}_\sigma$ through the translates
  $\varphi_x$, written with the theta function, and the resulting value of $\sum_i \lVert u_i
  \rVert^2(P_\sigma)$;
- the invariance of $\lVert \theta \rVert(\tau, \cdot)$ under the lattice, from the functional
  equation of $\theta$.

## Depends on

- [Heights of integral points through the theta embedding](heights-through-the-theta-embedding.md),
  for the setting and $\overline{\mathcal{F}}$
- [Base-point multiplicities of a hermitian linear system](base-point-multiplicities.md), for
  $\beta_\sigma$
- [Riemann Theta](../../../../algebraic-curves/javanpeykar-s-bound-for-belyi-curves/arakelov-invariants/riemann-theta.md),
  for the Riemann theta function in $\lVert \theta \rVert$

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: Lemma 5.4, p. 41, with the sentence before it on p. 40; the
  numbering agrees with arXiv:0907.1458v2. (not read; unverified)
