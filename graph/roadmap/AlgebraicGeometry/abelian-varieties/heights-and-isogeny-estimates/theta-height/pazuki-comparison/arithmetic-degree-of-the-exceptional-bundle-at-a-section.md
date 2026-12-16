# The arithmetic degree of the exceptional bundle at a section

Let $\pi \colon \mathcal{X} \to S$, $\overline{\mathcal{L}}$, $\overline{\mathcal{F}}$, the
base-point subscheme $\mathcal{B}_{\mathcal{F}}$, its blowing up $\nu \colon
\widetilde{\mathcal{X}} \to \mathcal{X}$, $E = \nu^*(\mathcal{B}_{\mathcal{F}})$ and the hermitian
line bundle $(\mathcal{O}(E), \lVert \cdot \rVert)$ on $\widetilde{\mathcal{X}}$ be as for the
[pulled-back bundle on the blow-up of the base points](isometric-splitting-on-the-blow-up-of-the-base-points.md).
Let $P$ be a section of $\pi$, and $\widetilde{P}$ a section of $\pi \circ \nu$ which
[lifts](lift-of-a-section-to-the-blow-up-of-the-base-points.md) $P$. Then, for every nonzero prime
ideal $\mathfrak{p}$ of $\mathcal{O}_K$, the multiplicity $\beta_{\mathfrak{p}}(\mathcal{L},
\mathcal{F}, P)$ of the [base-point multiplicities](base-point-multiplicities.md), the length at
$\mathfrak{p}$ of $P^* \mathcal{B}_{\mathcal{F}}$, coincides with the length at $\mathfrak{p}$ of
$\widetilde{P}^* E$, and the hermitian line bundle $\widetilde{P}^*(\mathcal{O}(E), \lVert \cdot
\rVert)$ on $S$ has [arithmetic degree](../../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-intersection-numbers.md)

$$\widehat{\deg} \, \widetilde{P}^* (\mathcal{O}(E), \lVert \cdot \rVert) = \sum_{\mathfrak{p}}
\beta_{\mathfrak{p}}(\mathcal{L}, \mathcal{F}, P) \log N\mathfrak{p} + \sum_{\sigma \colon K \to
\mathbb{C}} \beta_\sigma(\overline{\mathcal{L}}, \overline{\mathcal{F}}, P),$$

the first sum over the nonzero prime ideals $\mathfrak{p}$ of $\mathcal{O}_K$.

Pazuki's proof: by the equality of lengths, $\widetilde{P}^*(\mathcal{O}(E), \lVert \cdot \rVert)$
is defined by the arithmetic cycle $\bigl( \sum_{\mathfrak{p}} \beta_{\mathfrak{p}}(\mathcal{L},
\mathcal{F}, P) \, \mathfrak{p}, \sum_{\sigma} \beta_\sigma(\overline{\mathcal{L}},
\overline{\mathcal{F}}, P) \lVert \cdot \rVert_\sigma \bigr)$, which implies the formula.

## Depends on

- [The pulled-back bundle on the blow-up of the base points](isometric-splitting-on-the-blow-up-of-the-base-points.md),
  for $\nu$, $E$ and $(\mathcal{O}(E), \lVert \cdot \rVert)$
- [Lifting a section to the blow-up of the base points](lift-of-a-section-to-the-blow-up-of-the-base-points.md),
  for $\widetilde{P}$
- [Base-point multiplicities of a hermitian linear system](base-point-multiplicities.md), for
  $\beta_{\mathfrak{p}}$ and $\beta_\sigma$
- [Arithmetic degree and arithmetic intersection numbers](../../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-intersection-numbers.md),
  for $\widehat{\deg}$

## Proof depends on

This node has no prerequisites.

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: the proof of Proposition 4.1, pp. 35–36, equation (10); the
  numbering agrees with arXiv:0907.1458v2, §4.1, p. 14 there ("On the other hand, the arithmetic
  line bundle P̃⋆(O(E), ‖.‖) on S is defined by the arithmetic cycle
  `(Σ_{p∤∞} β_p(L, F, P)p, Σ_{σ|∞} β_σ(L, F, P)‖.‖_σ)`. Indeed, the multiplicity β_p(L, F, P)
  defined as the length at p of P⋆B_K, coincides with the length at p of P̃⋆E. This implies : (10)
  `deĝ P̃⋆(O(E), ‖.‖) = Σ_{p∤∞} β_p(L, F, P) log(Np) + Σ_{σ|∞} β_σ(L, F, P)`"). (not read; unverified)
