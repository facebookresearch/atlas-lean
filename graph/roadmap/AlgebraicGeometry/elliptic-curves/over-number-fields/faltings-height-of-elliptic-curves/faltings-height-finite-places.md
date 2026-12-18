# The finite places in Silverman's formula for the Faltings height

Let $L$ be a number field with ring of integers $\mathcal{O}_L$, let $E$ be an elliptic curve over
$L$, and let $\omega$ be the invertible $\mathcal{O}_L$-module of the
[Faltings height of $E/L$](faltings-height-over-the-field-of-definition.md), so that
$\omega \otimes_{\mathcal{O}_L} L = H^0(E, \Omega^1_{E/L})$. Let
$\beta_E = \Delta_W \, \omega_W^{\otimes 12} \in (\omega \otimes_{\mathcal{O}_L} L)^{\otimes 12}$ be the
nonzero element given by any Weierstrass equation $W$ of $E$ over $L$, with discriminant $\Delta_W$
and [invariant differential](invariant-differential-of-a-weierstrass-equation.md) $\omega_W$. For a
maximal ideal $\mathfrak{p}$ of $\mathcal{O}_L$ let $\operatorname{ord}_\mathfrak{p}(\beta_E)$ be the
integer $k$ such that $\beta_E$ generates
$\mathfrak{p}^k \, (\omega^{\otimes 12} \otimes_{\mathcal{O}_L} \mathcal{O}_{L,\mathfrak{p}})$.

**Theorem.** For every maximal ideal $\mathfrak{p}$ of $\mathcal{O}_L$,
$\operatorname{ord}_\mathfrak{p}(\beta_E) = v_\mathfrak{p}(\Delta_{E/L})$, the exponent of
$\mathfrak{p}$ in the [minimal discriminant](../../over-local-fields-and-reduction/reduction-of-elliptic-curves/minimal-discriminant.md) $\Delta_{E/L}$. Hence

$$\sum_{\mathfrak{p}} \operatorname{ord}_\mathfrak{p}(\beta_E) \log \#(\mathcal{O}_L / \mathfrak{p})
  = \log N_{L/\mathbb{Q}}(\Delta_{E/L}).$$

*Proof* (Silverman, p. 255; Conrad, Theorems 2.6 and 5.5). Fix $\mathfrak{p}$ and a Weierstrass equation $W_\mathfrak{p}$ of $E$
minimal at $\mathfrak{p}$, with discriminant $\Delta_\mathfrak{p}$ and invariant differential
$\alpha_\mathfrak{p}$, so that $v_\mathfrak{p}(\Delta_\mathfrak{p}) = v_\mathfrak{p}(\Delta_{E/L})$.
The module $\omega \otimes_{\mathcal{O}_L} \mathcal{O}_{L,\mathfrak{p}}$ is the module
$\varepsilon^* \Omega^1$ of the Néron model of $E$ over $\mathcal{O}_{L,\mathfrak{p}}$ (the Néron
model over $\mathcal{O}_L$ localizes), and $\alpha_\mathfrak{p}$ generates it, whatever the reduction
type of $E$ at $\mathfrak{p}$: the smooth locus of the minimal Weierstrass model is the identity
component of the Néron model (Conrad, Theorem 5.5), an open subgroup containing the zero section,
and on that smooth locus $\Omega^1$ is free on the invariant differential of the equation (Conrad,
Theorem 2.6 and Definition 2.7); so $\alpha_\mathfrak{p}^{\otimes 12}$
generates $\omega^{\otimes 12} \otimes_{\mathcal{O}_L} \mathcal{O}_{L,\mathfrak{p}}$. Since $\beta_E$
does not depend on the Weierstrass equation (the transformation laws of the discriminant and the
invariant differential; Conrad, p. 6),
$\beta_E = \Delta_\mathfrak{p} \, \alpha_\mathfrak{p}^{\otimes 12}$, and
$\operatorname{ord}_\mathfrak{p}(\beta_E) = v_\mathfrak{p}(\Delta_\mathfrak{p})$. Summing over
$\mathfrak{p}$ gives $\log \prod_\mathfrak{p} \#(\mathcal{O}_L/\mathfrak{p})^{v_\mathfrak{p}(\Delta_{E/L})} = \log N_{L/\mathbb{Q}}(\Delta_{E/L})$.

## Depends on

- [Absolute norm of an ideal](../../../../RingTheory/dedekind-domains/ideal-absolute-norm.md), for
  $N_{L/\mathbb{Q}}(\Delta_{E/L}) = \#(\mathcal{O}_L / \Delta_{E/L})$ and $N(IJ) = N(I) N(J)$
- [Faltings height of an elliptic curve over its field of definition](faltings-height-over-the-field-of-definition.md),
  for $\omega$
- [The Faltings height of an elliptic curve computed with a rational section](faltings-height-with-a-rational-section.md),
  for $\operatorname{ord}_\mathfrak{p}$
- [The invariant differential of a Weierstrass equation](invariant-differential-of-a-weierstrass-equation.md),
  for $\beta_E$
- [Minimal discriminant of an elliptic curve over a number field](../../over-local-fields-and-reduction/reduction-of-elliptic-curves/minimal-discriminant.md), for
  $\Delta_{E/L}$

## Proof depends on

- [Néron model of an abelian variety over the ring of integers of a number field](../../../abelian-varieties/heights-and-isogeny-estimates/stable-faltings-height/neron-model-over-a-ring-of-integers.md),
  item 2, for the localization of $\mathcal{E}$ at $\mathfrak{p}$
- [Minimal Weierstrass models and the identity component of the Néron model](minimal-weierstrass-model-and-neron-model.md),
  item 3, for the generator $\alpha_\mathfrak{p}$
- [The invariant differential of a Weierstrass equation](invariant-differential-of-a-weierstrass-equation.md),
  item 3, for $\beta_E = \Delta_\mathfrak{p} \, \alpha_\mathfrak{p}^{\otimes 12}$

## Sources

- J. H. Silverman, "Heights and elliptic curves", in G. Cornell and J. H. Silverman (eds.),
  *Arithmetic Geometry* (Storrs, 1984), Springer, New York, 1986, 253–265,
  <https://doi.org/10.1007/978-1-4613-8655-1_10>: proof of Proposition 1.1, p. 255, the minimal
  equation (2) at $v \in M_K^0$ with $v(\Delta_v) = v(\Delta_{E/K})$, the section
  $\beta = \Delta \cdot (dx / (2y + a_1 x + a_3))^{\otimes 12}$, the generator $\alpha_v$ of
  $\omega_{\mathcal{E}/R_v}$, $\beta = \Delta_v \alpha_v^{\otimes 12}$, the contribution
  $\log \#(R_v / R_v \Delta_v) = \log \| N_{K/\mathbb{Q}} \Delta_{E/K} \|_v$ of $v$ to
  $\deg(\omega^{\otimes 12})$, and the total
  $\frac{1}{12 [K : \mathbb{Q}]} \log |N_{K/\mathbb{Q}} \Delta_{E/K}|$ of the finite places in
  $h(E/K)$ (cited as stated).
- B. Conrad, "Minimal models for elliptic curves", notes (version of 21 November 2015),
  <http://math.stanford.edu/~conrad/papers/minimalmodel.pdf>: Theorem 2.6 and Definition 2.7, p. 3
  ($\Omega^1$ of the smooth locus $W^{\mathrm{sm}}$ of an integral Weierstrass model $W$ is free on
  an invariant differential); p. 6, the discussion before Corollary 2.10 (the preferred invariant
  differential $\omega$ of a planar equation, and the independence of $\Delta \omega^{\otimes 12}$
  from the equation, by the transformation laws); Theorem 5.5, p. 14 (for a minimal Weierstrass
  model $W$ and any reduction type, the canonical map $W^{\mathrm{sm}} \to N(E)$ is an isomorphism
  onto the identity component $N(E)^0$). These give the local identity
  $\beta_E = \Delta_\mathfrak{p} \alpha_\mathfrak{p}^{\otimes 12}$ with $\alpha_\mathfrak{p}$ a
  generator of $\varepsilon^* \Omega^1$ of the Néron model at every maximal ideal, additive
  reduction included.
