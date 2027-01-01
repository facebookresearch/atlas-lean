# Double coset operators on weight-two cusp forms as maps of differentials

Let $N$ be a positive integer, $\Gamma$ a group of level $N$, $X = \mathfrak{H}^*/\Gamma$ the compact Riemann surface of
the [modular curve page](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/modular-curve-of-a-group-of-level-n.md),
and, for $f \in S_2(\Gamma)$, $\omega_f$ the holomorphic differential on $X$ whose pullback to $\mathfrak{H}$ is $f(z)\,dz$,
as in [weight-two modular forms and meromorphic differentials](../weight-two-modular-forms-and-meromorphic-differentials.md).
Let $\alpha \in \mathrm{GL}_2(\mathbb{Q})$ with $\det \alpha > 0$, let $\Gamma_\alpha = \Gamma \cap \alpha^{-1} \Gamma \alpha$,
$X_\alpha = \mathfrak{H}^*/\Gamma_\alpha$, and let $\pi_1, \pi_2 \colon X_\alpha \to X$ be the holomorphic maps induced by
$z \mapsto z$ and $z \mapsto \alpha z$, as on the
[Hecke endomorphisms page](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md).
Write $\pi_2^*$ for the pullback of meromorphic differentials from $X$ to $X_\alpha$ and $\mathrm{Tr}_{\pi_1}$ for the
trace along $\pi_1$ of meromorphic differentials on $X_\alpha$: if $\Gamma = \bigsqcup_i \Gamma_\alpha \beta_i$ and $\eta$ is a
meromorphic differential on $X_\alpha$ that pulls back to $\mathfrak{H}$ as $h(z)\,dz$, then $\mathrm{Tr}_{\pi_1} \eta$ is the
meromorphic differential on $X$ whose pullback to $\mathfrak{H}$ is $\sum_i h(\beta_i z)\, d(\beta_i z)$. Then, for the
[double coset operator](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/double-coset-operator-on-weight-two-cusp-forms.md)
$[\Gamma \alpha \Gamma]_2$,

$$\omega_{f \mid [\Gamma \alpha \Gamma]_2} = \mathrm{Tr}_{\pi_1}\bigl(\pi_2^* \omega_f\bigr) \qquad (f \in S_2(\Gamma)).$$

On $\mathfrak{H}$ this is the identity

$$(f \mid [\Gamma \alpha \Gamma]_2)(z)\, dz = \sum_i f(\alpha \beta_i z)\, d(\alpha \beta_i z),$$

where $\Gamma \alpha \Gamma = \bigsqcup_i \Gamma \alpha \beta_i$.

## Depends on

- [Modular curve of a group of level $N$ and its standard model over $\mathbb{Q}$](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/modular-curve-of-a-group-of-level-n.md),
  for the compact Riemann surfaces $\mathfrak{H}^*/\Gamma$ and $\mathfrak{H}^*/\Gamma_\alpha$
- [Weight-two modular forms and meromorphic differentials on $\mathfrak{H}^*/\Gamma$](../weight-two-modular-forms-and-meromorphic-differentials.md),
  for $\omega_f$
- [The double coset operator $[\Gamma \alpha \Gamma]_2$ on weight-two cusp forms](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/double-coset-operator-on-weight-two-cusp-forms.md)
- [Hecke endomorphisms $\xi_n$ of the Jacobian of a modular curve](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md),
  for $\Gamma_\alpha$, $\pi_1$ and $\pi_2$

## Proof depends on

- [The double coset operator $[\Gamma \alpha \Gamma]_2$ on weight-two cusp forms](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/double-coset-operator-on-weight-two-cusp-forms.md),
  for $f \mid [\Gamma \alpha \Gamma]_2 = \sum_\nu f \mid_2 \alpha_\nu$ over any decomposition
  $\Gamma \alpha \Gamma = \bigsqcup_\nu \Gamma \alpha_\nu$
- [Weight-two modular forms and meromorphic differentials on $\mathfrak{H}^*/\Gamma$](../weight-two-modular-forms-and-meromorphic-differentials.md),
  for the injectivity of $f \mapsto \omega_f$ and of the pullback to $\mathfrak{H}$

## Expansion

This node is still to be broken down. A good expansion states and links:

- the decomposition $\Gamma \alpha \Gamma = \bigsqcup_i \Gamma \alpha \beta_i$ for $\Gamma = \bigsqcup_i \Gamma_\alpha \beta_i$
  (Milne's course notes, Lemma 5.30);
- the identity $(f \mid_2 \beta)(z)\, dz = f(\beta z)\, d(\beta z)$ for $\beta \in \mathrm{GL}_2(\mathbb{Q})$ with
  $\det \beta > 0$, from $d(\beta z) = \det(\beta)\,(c z + d)^{-2}\, dz$ and the weight-two slash action
  $(f \mid_2 \beta)(z) = \det(\beta)\,(c z + d)^{-2} f(\beta z)$;
- the computation of $\mathrm{Tr}_{\pi_1}(\pi_2^* \omega_f)$ on $\mathfrak{H}$: $\pi_2^* \omega_f$ pulls back to
  $f(\alpha z)\, d(\alpha z)$, and the trace sums its pullbacks along the $\beta_i$;
- that $\mathrm{Tr}_{\pi_1}$ is well defined and independent of the $\beta_i$: the sum is invariant under $\Gamma$ and
  meromorphic at the cusps.

## Sources

- Shimura (1973), as cited on the page on [weight-two cusp forms as holomorphic $1$-forms](../cusp-forms-as-one-forms-on-the-modular-jacobian.md):
  §1, p. 525, and §2, p. 527 (not read; unverified), for the correspondence $X(\Gamma' \alpha \Gamma)$, the locus of
  $z \times \alpha(z)$ modulo $\Gamma \times \Gamma'$, with (1.3), and for the definition
  $(f \mid [\alpha]_k)(z) = \det(\alpha)^{k/2} (c z + d)^{-k} f(\alpha(z))$.
- J. S. Milne, *Modular Functions and Modular Forms*, course notes, version 1.31 (2017),
  <https://www.jmilne.org/math/CourseNotes/MF.pdf>: Lemma 5.30, p. 80 (if $\Gamma = \bigcup (\Gamma \cap \alpha^{-1} \Gamma \alpha) \beta_i$
  is a disjoint union, then so is $\Gamma \alpha \Gamma = \bigcup \Gamma \alpha_i$ with $\alpha_i = \alpha \beta_i$), and the
  paragraph after its proof, p. 81 (a modular form regarded as a $k$-fold differential, and $T(p)$ as a pullback
  followed by a trace); Remark 4.8, p. 50 (the computation $d(\gamma z) = (c z + d)^{-2}\, dz$ for
  $\gamma \in \mathrm{SL}_2(\mathbb{Z})$).
- W. Stein, *Modular Forms: A Computational Approach*, Graduate Studies in Mathematics 79, American Mathematical
  Society, 2007; author's version <https://wstein.org/books/modform/stein-modform.pdf>, page numbers of that version:
  §3.1, p. 37 (for $\Gamma_0(N)$ and a prime $p \nmid N$, the Hecke operator $T_p$ as $\pi_{1*} \circ \pi_2^*$ on
  differentials, for the two maps $X_0(pN) \to X_0(N)$ of (3.1.1)). Stein writes this description for every $n$ prime
  to $N$; his two maps are defined through cyclic subgroups of order $n$, while the
  [Hecke operator $T_n$](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md)
  of this construction sums the operators of all the distinct double cosets $\Gamma \beta \Gamma$. For $n = p^2$ with $p \nmid N$ and
  $\Gamma = \Gamma_0(N)$, that sum contains, besides the double coset of $\mathrm{diag}(1, p^2)$, the double coset of
  $p\gamma$ for $\gamma \in \Gamma_0(N)$ with $\gamma \equiv \mathrm{diag}(p^{-1}, p) \pmod N$, whose operator is the
  identity of $S_2(\Gamma_0(N))$ by the normalization of the slash action.
