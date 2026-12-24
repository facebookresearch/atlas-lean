# Hecke operators on cusp forms and Hecke endomorphisms of the Jacobian

Let $N$ be a positive integer, $\Gamma$ a group of level $N$, $J$ the Jacobian of the
[modular curve $X_\Gamma$](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/modular-curve-of-a-group-of-level-n.md), with $J(\mathbb{C})$ the Jacobian of
$\mathfrak{H}^*/\Gamma$, and let $\mu \colon S_2(\Gamma) \to D_J$ be the isomorphism of
[weight-two cusp forms with holomorphic $1$-forms](cusp-forms-as-one-forms-on-the-modular-jacobian.md). For
$\alpha \in \mathrm{GL}_2(\mathbb{Q})$ with $\det \alpha > 0$, let $[\Gamma \alpha \Gamma]_2$ be the
[double coset operator](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/double-coset-operator-on-weight-two-cusp-forms.md) on $S_2(\Gamma)$, and $\{\Gamma \alpha \Gamma\}$ the endomorphism of
$J$ of [Hecke endomorphisms](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md). Then

$$\mu \circ [\Gamma \alpha \Gamma]_2 = \delta\{\Gamma \alpha \Gamma\} \circ \mu,$$

with $\delta$ the pullback of [holomorphic $1$-forms](holomorphic-one-forms-and-tangent-space.md). Consequently, for
every $n \ge 1$, the Hecke operator $T_n$ and the Hecke endomorphism $\xi_n$ satisfy

$$\mu \circ T_n = \delta\xi_n \circ \mu, \qquad \text{that is}, \qquad \mu(g \mid T_n) = \delta\xi_n(\mu(g)) \quad (g \in S_2(\Gamma)).$$

In particular, if $f \in S_2(\Gamma)$ satisfies $f \mid T_n = a_n f$ for all $n$, then $\delta\xi_n$ maps $\mu(f)$ onto
$a_n \mu(f)$.

The first identity is the case $\Gamma' = \Gamma$ of Shimura's (1.3), which he states for a second group $\Gamma'$ of
level $M$, with its own Jacobian $J'$ and isomorphism $\mu'$, and for $\alpha \in \mathbb{R} \cdot \mathrm{GL}_2(\mathbb{Q})$ with
$\det(\alpha) > 0$, in the form $\mu \circ [\Gamma' \alpha \Gamma]_2 = \delta\{\Gamma' \alpha \Gamma\} \circ \mu'$.

## Depends on

- [Weight-two cusp forms as holomorphic $1$-forms on the modular Jacobian](cusp-forms-as-one-forms-on-the-modular-jacobian.md)
- [Modular curve of a group of level $N$ and its standard model over $\mathbb{Q}$](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/modular-curve-of-a-group-of-level-n.md), for $J$
- [The double coset operator $[\Gamma \alpha \Gamma]_2$ on weight-two cusp forms](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/double-coset-operator-on-weight-two-cusp-forms.md), for $[\Gamma \alpha \Gamma]_2$
- [Hecke operators $T_n$ on weight-two cusp forms for a group of level $N$](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md)
- [Hecke endomorphisms $\xi_n$ of the Jacobian of a modular curve](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md)
- [Holomorphic $1$-forms and tangent space of a complex abelian variety](holomorphic-one-forms-and-tangent-space.md), for $\delta$

## Proof depends on

- [Holomorphic $1$-forms and tangent space of a complex abelian variety](holomorphic-one-forms-and-tangent-space.md), for the behaviour of $\delta$ under sums and composition
- [Hecke operators $T_n$ on weight-two cusp forms for a group of level $N$](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md), for $T_n = T_m T_q$
- [The $\mathbb{C}$-linearity of $\mu$ and its description by Abel–Jacobi pullback](cusp-forms-as-one-forms-on-the-modular-jacobian.md)
- [The right action $g \mid T_n = (g \mid T_m) \mid T_q$](../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-operators-on-q-expansions/hecke-operators/hecke-t.md),
  with $q$ the largest divisor of $n$ prime to $N$ and $m = n/q$
- [The single double coset of $\operatorname{diag}(1,m)$ defining $T_m$](../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-operators-on-q-expansions/hecke-operators/hecke-tm.md)
- [Finiteness of the set of double cosets indexing $T_q$](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/finitely-many-double-cosets-in-the-hecke-operator-tq.md)
- [The sum $g \mid T_q = \sum_\beta (g \mid [\Gamma \beta \Gamma]_2)$](../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-operators-on-q-expansions/hecke-operators/hecke-tq-apply-eq-sum.md),
  with one representative per double coset of integral matrices $\beta$ satisfying
  $\det \beta = q$ and $\beta \equiv \operatorname{diag}(1,q) \pmod N$
- [Hecke endomorphisms $\xi_n$ of the Jacobian of a modular curve](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md), for $\xi_n = \xi_m \xi_q$,
  with $\xi_m$ attached to the same diagonal matrix as $T_m$ and $\xi_q = \sum_\beta \{\Gamma \beta \Gamma\}$ over the same double cosets as $T_q$

## Expansion

The commutative diagrams (7.2.2) and (7.2.6) of Shimura's *Introduction*, as cited by Shimura (1973),
p. 525, remain to be linked. For the correspondence with maps $\pi_1$ and $\pi_2$ induced by
$z \mapsto z$ and $z \mapsto \alpha z$, respectively, the missing comparisons on holomorphic differentials are:

- the identification of $[\Gamma \alpha \Gamma]_2$ under $g \mapsto g(z)\,dz$ with pullback along $\pi_2$ followed by trace along $\pi_1$;
- the identification of $\delta((\pi_2)_* \circ \pi_1^*)$ under Abel–Jacobi pullback with the same operator on differentials of $X_\Gamma$.

## Sources

- G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math. Soc.
  Japan 25 (1973), 523–544, <https://doi.org/10.2969/jmsj/02530523>: §1, p. 525 ((1.3), the definitions of
  $T_n$ and $\xi_n$, and $\mu \circ T_n = \delta\xi_n \circ \mu$); p. 526 (in the proof of Theorem 1).
- G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publ. Math. Soc.
  Japan 11, Iwanami Shoten and Princeton University Press, 1971: (7.2.2), (7.2.6) and §3.4, as cited in Shimura (1973) above; not read for this page.
- E. Kani, *Endomorphisms of Jacobians of modular curves*, Arch. Math. (2008); read in the author's version: §3, p. 5
  (double cosets acting on cusp forms); §4, p. 8, proof of Proposition 14 (the action of the extended Hecke algebra on
  $S_2(\Gamma)$ agrees with its double-coset action).
- F. Brunault, *On the modularity of endomorphism algebras*, Bull. Polish Acad. Sci. Math. 71 (2023), 23–33; read in
  arXiv:1705.08225, version of 19 January 2020: §2, pp. 2–3 (adelic double-coset actions on curve differentials and on
  Jacobians of geometrically connected modular curves, compared via the differential at the origin).
