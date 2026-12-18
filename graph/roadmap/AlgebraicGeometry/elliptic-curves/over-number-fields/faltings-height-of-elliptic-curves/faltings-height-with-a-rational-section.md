# The Faltings height of an elliptic curve computed with a rational section

Let $L$ be a number field with ring of integers $\mathcal{O}_L$, let $E$ be an elliptic curve over $L$,
and let $\omega$, with the metrics $\| \cdot \|_\sigma$ for the embeddings $\sigma : L \to \mathbb{C}$,
be the hermitian line bundle on $\operatorname{Spec} \mathcal{O}_L$ that defines the
[Faltings height $h_{\mathrm{Fal}}(E/L)$](faltings-height-over-the-field-of-definition.md). For $n \ge 1$
give $\omega^{\otimes n}$ the metrics with $\| s^{\otimes n} \|_\sigma = \| s \|_\sigma^n$. For a nonzero
element $t$ of $(\omega \otimes_{\mathcal{O}_L} L)^{\otimes n}$ and a maximal ideal $\mathfrak{p}$ of
$\mathcal{O}_L$, let $\operatorname{ord}_\mathfrak{p}(t)$ be the integer $k$ such that $t$ generates
$\mathfrak{p}^k \, (\omega^{\otimes n} \otimes_{\mathcal{O}_L} \mathcal{O}_{L,\mathfrak{p}})$; it is $0$ for
all but finitely many $\mathfrak{p}$.

**Theorem.**

1. For every nonzero $s \in \omega$,

    $$h_{\mathrm{Fal}}(E/L) = \frac{1}{[L : \mathbb{Q}]} \Bigl( \log \# \bigl( \omega / s \mathcal{O}_L \bigr)
      - \frac{1}{2} \sum_{\sigma : L \to \mathbb{C}} \log \Bigl( \frac{i}{2} \int_{E_\sigma(\mathbb{C})} s \wedge \bar s \Bigr) \Bigr),$$

    and the right-hand side does not depend on $s$.

2. For every $n \ge 1$ and every nonzero $t \in (\omega \otimes_{\mathcal{O}_L} L)^{\otimes n}$,

    $$n \, [L : \mathbb{Q}] \, h_{\mathrm{Fal}}(E/L) = \widehat{\deg}(\bar\omega^{\otimes n})
      = \sum_{\mathfrak{p}} \operatorname{ord}_\mathfrak{p}(t) \log \#(\mathcal{O}_L / \mathfrak{p})
      - \sum_{\sigma : L \to \mathbb{C}} \log \| t \|_\sigma .$$

*Proof.* The class of $\bar\omega^{\otimes n}$ is that of the arithmetic divisor
$(\operatorname{div}(t), -\log \| t \|^2)$ of a nonzero rational section $t$; $\widehat{\deg}$ is additive
under tensor products and vanishes on principal arithmetic divisors, which gives item 2 and its
independence of $t$. Item 1 is item 2 for $n = 1$ and $t = s$, where
$\sum_\mathfrak{p} \operatorname{ord}_\mathfrak{p}(s) \log \#(\mathcal{O}_L/\mathfrak{p}) = \log \#(\omega / s\mathcal{O}_L)$
and $\log \| s \|_\sigma = \frac{1}{2} \log \bigl( \frac{i}{2} \int s \wedge \bar s \bigr)$.

## Depends on

- [Faltings height of an elliptic curve over its field of definition](faltings-height-over-the-field-of-definition.md),
  for $\omega$, its metrics and $h_{\mathrm{Fal}}(E/L)$

## Proof depends on

- [Arithmetic degree and arithmetic intersection numbers](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-intersection-numbers.md),
  for the class $\hat c_1(\bar\omega^{\otimes n}) = [(\operatorname{div}(t), -\log \| t \|^2)]$ of any
  nonzero rational section $t$, the additivity of $\hat c_1$ and $\widehat{\deg}$ under tensor
  products, and the vanishing of $\widehat{\deg}$ on principal arithmetic divisors
- [Principal Arakelov divisors have size one](../../../arakelov-geometry/arakelov-divisors/size-principal.md),
  for the product formula behind the independence of $s$

## Sources

- J. H. Silverman, "Heights and elliptic curves", in G. Cornell and J. H. Silverman (eds.),
  *Arithmetic Geometry* (Storrs, 1984), Springer, New York, 1986, 253–265,
  <https://doi.org/10.1007/978-1-4613-8655-1_10>: p. 255, "The height $h(E/K)$ is defined as
  $1/[K : \mathbb{Q}]$ times the degree of the metrized line bundle $\omega_{\mathcal{E}/R}$, where
  $\mathcal{E}/R$ is a Néron model for $E/K$", and the computation of the degree of
  $\omega^{\otimes 12}$ with a meromorphic section; p. 256, the archimedean contribution
  $\frac{n_v}{[K : \mathbb{Q}]} \log \bigl( \frac{i}{2} \int \alpha \wedge \bar\alpha \bigr)^{1/2}$,
  printed without the minus sign that the final contribution
  $-(n_v / 12 [K : \mathbb{Q}]) \log(|\Delta(\tau_v)| \operatorname{Im}(\tau_v)^6)$ on the same page
  carries; p. 254, Remark 1.2 (1), the height is not the stabilized height.
- P. Deligne, "Preuve des conjectures de Tate et de Shafarevitch [d'après G. Faltings]", Séminaire
  Bourbaki, exposé 616 (1983/84), Astérisque 121–122 (1985), 25–41,
  <http://www.numdam.org/item/SB_1983-1984__26__25_0/>: §1.1, pp. 25–26, the degree
  $\deg \mathcal{L} = -\log \prod_v \| \ell \|_v$ of a line with absolute values, and
  $\#(L_{\mathcal{O}} / \mathcal{O} \ell) = \prod_{v \text{ finite}} \| \ell \|_v^{-1}$ for an
  $\mathcal{O}$-form; §1.2, p. 26, the metric $\frac{1}{(2\pi)^g} \int |\alpha \wedge \bar\alpha|$,
  with Faltings' $\frac{1}{2^g} |\alpha \wedge \bar\alpha|$; p. 27, $h(A) = \frac{1}{[k : \mathbb{Q}]} \deg \omega(A)$.
