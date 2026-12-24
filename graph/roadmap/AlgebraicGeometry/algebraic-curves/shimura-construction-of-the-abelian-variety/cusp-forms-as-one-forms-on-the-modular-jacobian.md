# Weight-two cusp forms as holomorphic $1$-forms on the modular Jacobian

Let $N$ be a positive integer and $\Gamma$ a group of level $N$, that is,
$\Gamma_1(N) \subset \Gamma \subset \Gamma_0(N)$, let $\mathfrak{H}^* = \mathfrak{H} \cup \mathbb{Q} \cup \{\infty\}$, and let $J$ be the
[Jacobian](../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/jacobian.md) of the compact Riemann surface $\mathfrak{H}^*/\Gamma$, a complex abelian variety, with
$D_J$ its space of [holomorphic $1$-forms](holomorphic-one-forms-and-tangent-space.md). Let
$\psi \colon \mathfrak{H}^* \to J$ be the composite of the natural map $\mathfrak{H}^* \to \mathfrak{H}^*/\Gamma$ with an
[Abel–Jacobi map](../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/of-curve.md) $\mathfrak{H}^*/\Gamma \to J$, and let $S_2(\Gamma)$ be the space of weight-two
[cusp forms](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/cusp-form.md) for $\Gamma$.

There is an isomorphism $\mu \colon S_2(\Gamma) \to D_J$ of complex vector spaces determined by

$$\delta\psi(\mu(f)) = f(z)\,dz \qquad (f \in S_2(\Gamma)),$$

where $\delta\psi$ is the pullback of holomorphic $1$-forms along $\psi$ on $\mathfrak{H}$ and $z$ is the standard
coordinate on $\mathfrak{H}$.

## Depends on

- [Modular curve of a group of level $N$ and its standard model over $\mathbb{Q}$](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/modular-curve-of-a-group-of-level-n.md), for the compact Riemann surface $\mathfrak{H}^*/\Gamma$ and the Jacobian $J$ of $X_\Gamma$
- [Jacobian of a compact Riemann surface](../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/jacobian.md), for $J$
- [Abel–Jacobi map](../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/of-curve.md), for $\psi$
- [Holomorphic $1$-forms and tangent space of a complex abelian variety](holomorphic-one-forms-and-tangent-space.md), for $D_J$
- [Cusp form](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/cusp-form.md), for $S_2(\Gamma)$
- [Congruence subgroup $\Gamma_0(N)$](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md)
- [Congruence subgroup $\Gamma_1(N)$](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma1.md)

## Proof depends on

- [Jacobian of a smooth proper curve](../jacobians-and-compactified-jacobians/jacobians-of-curves/jacobian.md), for the algebraic side of the comparison for $X_\Gamma$
- [Abel–Jacobi map](../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/of-curve.md), for the map along which $D_J$ is pulled back
- [The Abel–Jacobi map is holomorphic](../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/of-curve-cont-mdiff.md)
- [The translate of a cusp form](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/translate-of-a-cusp-form.md), for $f\mid_2\sigma$ at infinity when $\sigma\in\mathrm{SL}_2(\mathbb{Z})$
- [$N$ is a strict period of $\sigma^{-1}\Gamma_1(N)\sigma$](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-forms-and-the-slash-action/nat-cast-mem-strict-periods-conj.md)
- [Differentiability at the missing exponential coordinate](../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/removing-the-singularity-at-a-periodic-cusp/differentiability-at-the-missing-exponential-coo.md), for the cusp function of $f\mid_2\sigma$ at $q=0$
- [Riemann's theorem on removable singularities](../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/riemann-removable-singularity.md), for the elliptic points
- [The divided differences of a holomorphic function are holomorphic](../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/differentiable-on-iterate-dslope.md), for division by a local parameter at a zero
- [Vanishing of all constant terms implies cuspidality](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-forms-and-the-slash-action/exists-cusp-form-of-cusp-const-term-eq-z.md), for the restriction to $\Gamma_1(N)$

## Expansion

This node is still to be broken down. A good expansion states and links:

- the identification of the Jacobian of the compact Riemann surface $\mathfrak{H}^*/\Gamma$ of the
  [modular curve page](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/modular-curve-of-a-group-of-level-n.md)
  with $J(\mathbb{C})$ for the Jacobian $J$ of $X_\Gamma$, through which it is a complex abelian variety;
- the isomorphism $f \mapsto f(z)\,dz$ of $S_2(\Gamma)$ onto the holomorphic differentials on $\mathfrak{H}^*/\Gamma$:
  $\Gamma$-invariance of $f(z)\,dz$ for weight two, and holomorphy at the elliptic points and at the cusps.
  The local statements needed are:
    - descent of invariant holomorphic differentials under $u\mapsto u^e$ at an elliptic point, where $e$ is the
      order of its stabilizer in the image of $\Gamma$ in $\mathrm{PSL}_2(\mathbb{Z})$ and $u$ is a local coordinate
      centred there in which the stabilizer acts by rotations;
    - for a holomorphic $g\colon\mathfrak{H}\to\mathbb{C}$ with $g\mid_2\gamma=g$ for every $\gamma\in\Gamma$,
      the equivalence at each cusp $\sigma\infty$, $\sigma\in\mathrm{SL}_2(\mathbb{Z})$, between vanishing of
      $g\mid_2\sigma$ at infinity and holomorphy of the differential induced by $g(z)\,dz$ in the cusp coordinate
      $q(\sigma z)=\exp(2\pi i z/h)$, where $h$ is the least positive integer for which some element of
      $\sigma^{-1}\Gamma\sigma$ acts by $z\mapsto z+h$;
- the isomorphism of $D_J$ onto the holomorphic differentials on $\mathfrak{H}^*/\Gamma$ by pullback along an Abel–Jacobi
  map, and its independence of the base point by the translation invariance of the holomorphic $1$-forms on $J$.

## Sources

- G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math. Soc.
  Japan 25 (1973), 523–544, <https://doi.org/10.2969/jmsj/02530523>: §1, p. 525 (the map $\psi$ and the isomorphism $\mu$ defined by $\delta\psi(\mu(f)) = f(z)\,dz$).
- H. Darmon, F. Diamond and R. Taylor, *Fermat's Last Theorem*, in Current Developments in Mathematics, 1995,
  International Press, 1994, pp. 1–154; read in the authors' version of 9 September 2007: §1.2, Lemma 1.12 (cusp forms
  as holomorphic differentials on the modular curve) and the paragraphs on Jacobians up to Theorem 1.15.
- M. H. Baker, E. González-Jiménez, J. González and B. Poonen, *Finiteness results for modular curves of genus at
  least 2*, Amer. J. Math. 127 (2005), 1325–1387; read in the authors' version: §3.1, p. 8 (pullback of $1$-forms from
  the Jacobian to the upper half-plane, for $\Gamma_1(N)$).
