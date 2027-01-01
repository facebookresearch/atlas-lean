# Weight-two modular forms and meromorphic differentials on $\mathfrak{H}^*/\Gamma$

Let $N$ be a positive integer, $\Gamma$ a group of level $N$, that is,
$\Gamma_1(N) \subset \Gamma \subset \Gamma_0(N)$, and $X = \mathfrak{H}^*/\Gamma$ the compact Riemann surface of the
[modular curve page](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/modular-curve-of-a-group-of-level-n.md),
with $p \colon \mathfrak{H} \to X$ the restriction of the quotient map. For
$\sigma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$ and a function $f$ on $\mathfrak{H}$ put
$(f \mid_2 \sigma)(z) = (c z + d)^{-2} f(\sigma z)$. The *width* of the cusp $\sigma\infty$ is the least positive
integer $h$ for which some element of $\sigma^{-1}\Gamma\sigma$ acts on $\mathfrak{H}$ by $z \mapsto z + h$.

A **meromorphic modular form of weight two** for $\Gamma$ is a meromorphic function $f$ on $\mathfrak{H}$ with
$f \mid_2 \gamma = f$ for every $\gamma \in \Gamma$ that is meromorphic at the cusps: for every
$\sigma \in \mathrm{SL}_2(\mathbb{Z})$, with $h$ the width of $\sigma\infty$, there is a function $g$, meromorphic on a
neighbourhood of $0$, with $(f \mid_2 \sigma)(z) = g(e^{2\pi i z/h})$ when $\operatorname{Im} z$ is large. For $f \neq 0$ and
$Q \in \mathfrak{H}$ let $\operatorname{ord}_Q(f)$ be the order of $f$ at $Q$, and for a cusp $Q = \sigma\infty$ let
$\operatorname{ord}_Q(f)$ be the order of $g$ at $0$.

For every such $f$ there is exactly one meromorphic differential $\omega_f$ on $X$ with

$$p^* \omega_f = f(z)\, dz,$$

where $z$ is the standard coordinate on $\mathfrak{H}$, and $f \mapsto \omega_f$ is an isomorphism of complex vector spaces from
the meromorphic modular forms of weight two for $\Gamma$ onto the meromorphic differentials on $X$. Let $f \neq 0$, and let
$P \in X$ be the image of $Q \in \mathfrak{H}^*$.

1. If $Q \in \mathfrak{H}$ and $e$ is the order of the stabilizer of $Q$ in the image of $\Gamma$ in
   $\mathrm{PSL}_2(\mathbb{Z})$, then $\operatorname{ord}_Q(f) = e\,\operatorname{ord}_P(\omega_f) + e - 1$. Here $e > 1$ exactly
   when $Q$ is an elliptic point, and at every other point of $\mathfrak{H}$ the two orders are equal.
2. If $Q$ is a cusp, then $\operatorname{ord}_Q(f) = \operatorname{ord}_P(\omega_f) + 1$.

So for $Q \in \mathfrak{H}$ the differential $\omega_f$ is holomorphic at $P$ if and only if $f$ is holomorphic at $Q$, and for a
cusp $Q = \sigma\infty$ it is holomorphic at $P$ if and only if $f \mid_2 \sigma$ vanishes at infinity. Hence $\omega_f$ is
holomorphic on $X$ if and only if $f$ is a [cusp form](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/cusp-form.md),
and $f \mapsto \omega_f$ maps $S_2(\Gamma)$ isomorphically onto the holomorphic differentials on $X$.

## Depends on

- [Modular curve of a group of level $N$ and its standard model over $\mathbb{Q}$](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/modular-curve-of-a-group-of-level-n.md), for the compact Riemann surface $\mathfrak{H}^*/\Gamma$
- [Cusp form](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/cusp-form.md), for $S_2(\Gamma)$ and the slash action
- [Congruence subgroup $\Gamma_0(N)$](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md)
- [Congruence subgroup $\Gamma_1(N)$](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma1.md)
- [Order of a meromorphic function at a point](../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/meromorphic-order-at.md)

## Proof depends on

- [Order of a meromorphic function as a local factorisation](../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/meromorphic-order-eq-int-iff.md), for the orders after a change of local parameter

## Remarks

The source's claims beyond the statement above. Items 1 and 2 have analogues in every even weight $2k$, for every subgroup
$\Gamma$ of finite index of $\mathrm{SL}_2(\mathbb{Z})$ (Milne, Lemma 4.11, p. 52). With $(c z + d)^{-2k}$ in place of
$(c z + d)^{-2}$, the definitions above give the meromorphic modular forms $f$ of weight $2k$ for $\Gamma$ and their orders
$\operatorname{ord}_Q(f)$. Such a form corresponds to a meromorphic $k$-fold differential $\omega$ on
$\mathfrak{H}^*/\Gamma$ with $p^* \omega = f(z)\,(dz)^k$. In a local parameter $t$ at a point $P$ it is
$\omega = \varphi(t)\,(dt)^k$ with $\varphi$ meromorphic, and $\operatorname{ord}_P(\omega)$ is the order of $\varphi$ at
$t = 0$. Let $f \neq 0$, and let $P$ be the image of $Q \in \mathfrak{H}^*$.

- If $Q \in \mathfrak{H}$ and $e$ is the order of the stabilizer of $Q$ in the image of $\Gamma$ in
  $\mathrm{PSL}_2(\mathbb{Z})$, then $\operatorname{ord}_Q(f) = e\,\operatorname{ord}_P(\omega) + k(e - 1)$, also for $e = 1$.
- If $Q$ is a cusp, then $\operatorname{ord}_Q(f) = \operatorname{ord}_P(\omega) + k$.

Items 1 and 2 are the case $k = 1$. The shifts come from the local parameters. For $Q \in \mathfrak{H}$ there are a local
coordinate $u$ centred at $Q$ and a local parameter $t$ at $P$ with $t = u^e$, so $(dt)^k = e^k u^{k(e - 1)}\,(du)^k$. At a
cusp $\sigma\infty$ of width $h$, with the points of $\mathfrak{H}$ written as $\sigma z$, the parameter
$q = e^{2\pi i z/h}$ gives $(dq)^k = (2\pi i/h)^k\,q^k\,(dz)^k$.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the invariance: $d(\gamma z) = (c z + d)^{-2}\, dz$ for $\gamma \in \Gamma$, so $f(z)\,dz$ is invariant under $\Gamma$ exactly when
  $f \mid_2 \gamma = f$ for every $\gamma \in \Gamma$;
- the descent of an invariant $f(z)\,dz$ to the part of $X$ where $p$ is a local isomorphism, its extension over the images
  of the elliptic points and over the cusps, and the converse, that a meromorphic differential on $X$ pulls back to
  $f(z)\,dz$ for a meromorphic modular form $f$ of weight two;
- the orders at an elliptic point: in a local coordinate $u$ centred at $Q$ in which the stabilizer acts by rotations,
  $u^e$ is a local parameter at $P$, and $g(u^e)\,d(u^e) = e\,u^{e-1} g(u^e)\,du$;
- the orders at a cusp $Q = \sigma\infty$: for the points $\sigma z$ of $\mathfrak{H}$ near $Q$, $q = e^{2\pi i z/h}$ is a local
  parameter at $P$, and $dq = (2\pi i/h)\, q\, dz$.

## Sources

- J. S. Milne, *Modular Functions and Modular Forms*, course notes, version 1.31 (2017),
  <https://www.jmilne.org/math/CourseNotes/MF.pdf>, Section 4, where $\Gamma$ is a subgroup of finite index of
  $\mathrm{SL}_2(\mathbb{Z})$ and a form of weight $2k$ belongs to a $k$-fold differential, so that weight two is $k = 1$:
  Definition 4.5 and the paragraph after it, p. 49 (meromorphic modular forms, and weakly modular functions, which satisfy
  only the transformation law); Example 4.10 (the chart at the image of an elliptic point); Remark 4.8, pp. 50–51 (the
  correspondence); Lemma 4.11, p. 52 (the orders, in every weight $2k$; see the Remarks).
  The criterion for cusp forms follows from the orders. Lemma 11.10,
  p. 114, states it for $\Gamma_0(N)$: the cusp forms of weight two correspond one-to-one to the holomorphic differentials
  on $X_0(N)$ over $\mathbb{C}$.
- W. Stein, *Modular Forms: A Computational Approach*, Graduate Studies in Mathematics 79, American Mathematical
  Society, 2007; author's version <https://wstein.org/books/modform/stein-modform.pdf>, page numbers of that version:
  §3.1, p. 36 (for $\Gamma_0(N)$: a cusp form of weight $2$ is a function $f$ on $\mathfrak{H}$ such that $f(z)\,dz$
  defines a holomorphic differential on $X_0(N)$).
- Shimura (1973), as cited on the page on [weight-two cusp forms as holomorphic $1$-forms](cusp-forms-as-one-forms-on-the-modular-jacobian.md):
  §1, p. 525 (not read; unverified), for the isomorphism given by $f \mapsto f(z)\,dz$, which rests on this correspondence.
