# L² estimates for the ∂̄ operator

This node is still to be broken down. It covers the $L^2$ existence theorems for the $\bar\partial$
operator on Kähler manifolds, going back to Kohn, Andreotti–Vesentini and Hörmander, and the
analytic methods built on them that the
[Nadel vanishing theorem for singular hermitian metrics](../vanishing-theorems-and-multiplier-ideals/nadel-vanishing-for-singular-hermitian-metrics.md),
the [Ohsawa–Takegoshi extension theorem](ohsawa-takegoshi-extension-theorem.md) and the
[volume of nef line bundles](../positivity-of-line-bundles/volume-of-a-line-bundle.md) use. It follows Demailly's *Analytic
Methods in Algebraic Geometry*, §§4, 5, 8 and 13, and §§1–2 of Ohsawa–Takegoshi.

Its basic statement is Demailly's Theorem 5.1: let $(X, \omega)$ be a Kähler manifold whose geodesic
distance is complete and $F$ a hermitian vector bundle on $X$ whose curvature operator $A =
[i\Theta_{F,h}, \Lambda_\omega]$ is positive definite on $\Lambda^{p,q} T^*_X \otimes F$ for some $q
\ge 1$. Then for every $g \in L^2(X, \Lambda^{p,q} T^*_X \otimes F)$ with $D'' g = 0$ and $\int_X
\langle A^{-1} g, g \rangle \, dV_\omega < \infty$ there is $f \in L^2(X, \Lambda^{p,q-1} T^*_X
\otimes F)$ with $D'' f = g$ and $\int_X |f|^2 \, dV_\omega \le \int_X \langle A^{-1} g, g \rangle
\, dV_\omega$.

## Remarks

The source's claims beyond the statement above.

In Demailly's CIME lectures, $F$ in (5.1) is a holomorphic vector bundle with smooth Hermitian
metric $h$, $D''=\bar\partial_F$, and the equations on $L^2$ forms hold in the sense of
distributions (§3, (3.6), and §5, pp. 31–32). The line bundle results are the
[L² estimate with curvature eigenvalues](positive-line-bundle-l2-estimate.md) and the
[estimate for a singular metric with a uniform lower bound](singular-metric-l2-estimate.md)
(§5, (5.2)–(5.3), p. 33).

## Depends on

- [Hermitian and Kähler manifolds](../../hodge-theory/kahler-hodge-theory/hermitian-and-kahler-manifolds.md),
  for the base metric and its volume form $dV_\omega=\omega^n/n!$, where $n=\dim_{\mathbb C}X$
- [Kähler identities for bundle-valued forms](bundle-valued-kahler-identities.md), for the Chern
  connection and its curvature
- [Bochner–Kodaira–Nakano identity and a priori estimate](bochner-kodaira-nakano-identity.md),
  for the operator $A$ and the pointwise and integral norms
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md),
  for square integrability with respect to $dV_\omega$
- [Currents of integration and the support theorems](currents-of-integration.md), for distributional
  derivatives and the curvature currents of singular metrics in Corollary (5.3)

## Proof depends on

- [Bochner–Kodaira–Nakano identity and a priori estimate](bochner-kodaira-nakano-identity.md),
  for (4.7) in the proof of (5.1)
- [Closed subspaces as ranges of orthogonal projections](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md),
  for the orthogonal decomposition relative to $\ker D''$ in (5.1)
- [Cauchy–Schwarz inequality](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md),
  for the pairing estimated using $A$ and $A^{-1}$ in (5.1)
- [Hahn–Banach extension with the same norm](../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-norm-preserving-extension.md),
  for the extension of the bounded functional $D''^* v \mapsto \langle v, g \rangle$ from the range
  of $D''^*$ to the whole $L^2$ space with the same norm, in the proof of (5.1)
- [Riesz representation theorem](../../../Analysis/hilbert-spaces/riesz-representation-hilbert.md), for
  the vector of the Hilbert space that represents the extended functional, in the proof of (5.1)
- [Schwarz–Pick lemma](../../../Analysis/complex-analysis/geometric-function-theory/schwarz-pick-lemma/schwarz-pick.md),
  for the Schwarz bound $|f(z)| \le |z|$ on the unit disc, its case $w = 0$ when $f(0) = 0$, to
  which the Schwarz lemma on polydiscs behind the Serre–Siegel lemma (6.13) reduces

## Expansion

A good expansion has pages for:

- Ohsawa's twisted a priori inequality (Demailly, Lemma 13.1 and (13.3)), the existence theorem
  (13.4) deduced from it and its approximate form (13.5), which Demailly uses for the extension
  theorem (13.6); and, for Ohsawa and Takegoshi's own proof, the identities of their §1 (after
  Calabi–Vesentini and Nakano), the a priori estimate of their §2, Proposition 1, for the operator
  $\bar\partial \circ \eta$, and their Theorem 2, which they derive from Andreotti and Vesentini's
  theorem and the Hahn–Banach theorem, together with the smooth strictly plurisubharmonic exhaustion
  functions of Stein manifolds (their §3, Proposition 3);
- the holomorphic Morse inequalities (Demailly (8.1)–(8.2)) for a hermitian line bundle on a compact
  complex manifold, proved through the spectral theory of the complex Laplace operator (Demailly
  refers to [Dem85b, 91] for the analytic details), and their Corollary (8.4): $h^q(X,
  \mathcal{O}(E) \otimes \mathcal{O}(kL)) = o(k^n)$ for $q \ge 1$ when $X$ is compact Kähler and $L$
  is nef. With the Riemann–Roch formula $\chi(X, kL) = \frac{(L^n)}{n!} k^n + o(k^n)$ this gives
  $\operatorname{Vol}(L) = (L^n)$ for nef $L$ (proof of Corollary (6.19)). The remark after (6.13)
  refers to Corollary (8.4) as "Corollary 8.3";
- the Riemann–Roch formula $\chi(X, kL) = \frac{(L^n)}{n!} k^n + o(k^n)$ on a compact complex
  manifold, a consequence of the Hirzebruch–Riemann–Roch theorem in that generality, which the
  standard results of coherent cohomology state only for smooth projective varieties; Esnault and
  Viehweg also use it, for their Lemma 5.8;
- complete Kähler metrics: every weakly pseudoconvex Kähler manifold carries one (Demailly, the
  observation before (5.2), p. 34), and so does $X_c \setminus Y$ for $X$ weakly pseudoconvex
  Kähler, exhausted by the sublevel sets $X_c$, and $Y = \sigma^{-1}(0)$ an analytic subset defined
  by a section of a hermitian vector bundle (Lemma (12.9), p. 116), so that (5.1) applies on the
  complement of the polar set of a weight. For an arbitrary analytic subset $Z$, $\Omega \setminus
  Z$ is complete Kähler whenever $\Omega$ is a relatively compact open subset of a Kähler manifold
  and $\Omega$ itself carries a complete Kähler metric, in particular for the sublevel sets $\Omega
  = X_c$ of a weakly pseudoconvex $X$ (Demailly 1982, Théorème 1.5 and Remarque 1.6, p. 464);
- the Serre–Siegel lemma (Demailly (6.13), p. 45, proved from the Schwarz lemma on polydiscs, which
  reduces to the unit disc along complex lines through the centre): for a holomorphic line bundle
  $L$ on a compact complex manifold with $\kappa(L) \ge 0$, $h^0(X, mL) = O(m^{\kappa(L)})$ for $m
  \ge 1$ and $\kappa(L)$ is the smallest exponent with this property, while $h^0(X, mL) = 0$ for all
  $m \ge 1$ when $\kappa(L) = -\infty$; the volume is finite, and $L$ is big if and only if its
  volume is positive.

A good expansion also states and links:

- the $L^2$ domains of $D''$ and its adjoint on a complete Kähler manifold, for the statement
  and proof of (5.1)
- the cut-off functions that the completeness of the metric provides and simultaneous approximation
  in $L^2$ of $u$, $D''u$ and $D''^*u$ by smooth compactly supported forms and their derivatives
  (Demailly, CIME lectures, proof of (5.1), pp. 31–32), for the passage from (4.7) to (5.1)

## Sources

- J.-P. Demailly, *L² Vanishing Theorems for Positive Line Bundles and Adjunction Theory*,
  CIME lectures, Cetraro, 1994, [arXiv:alg-geom/9410022v3](https://arxiv.org/abs/alg-geom/9410022v3)
  (28 February 1995), §3, (3.6)–(3.7), pp. 23–24; §4, (4.5)–(4.7), pp. 28–29; §5, Theorem
  (5.1) and its proof, pp. 31–32, and Theorem (5.2) and Corollary (5.3), p. 33.
- J.-P. Demailly, *Analytic Methods in Algebraic Geometry*, Surveys of Modern Mathematics 1, Higher
  Education Press and International Press, 2012; author's version of July 2011,
  <https://www-fourier.univ-grenoble-alpes.fr/~demailly/manuscripts/analmeth_book.pdf>: (3.10) (the
  notations $e^{-2\varphi}$ and $e^{-\varphi}$ for the metric of a line bundle), pp. 25–26, and
  Definition (3.12) ($\lVert \xi \rVert_h = |\theta(\xi)| e^{-\varphi}$ for singular metrics), p.
  26; §4.C, (4.5)–(4.7), p. 30, and (4.10), p. 31; §5.A, Theorems (5.1) and (5.2) and Corollary
  (5.3), pp. 32–35; Proposition (5.7), p. 37; Theorem (5.11), p. 39; §8.A, (8.1)–(8.4), pp. 62–63;
  §13.A–B, Lemma (13.1), (13.3), Proposition (13.4) and Remark (13.5), pp. 122–125; Lemma (6.13) and
  the remark after it, p. 45; Lemma (6.18) and Corollary (6.19), p. 48.
- J.-P. Demailly, "Estimations $L^2$ pour l'opérateur $\bar\partial$ d'un fibré vectoriel holomorphe
  semi-positif au-dessus d'une variété kählérienne complète", Ann. Sci. École Norm. Sup. (4) 15
  (1982), 457–511: Théorème 1.5 and Remarque 1.6, p. 464.
- T. Ohsawa and K. Takegoshi, "On the extension of $L^2$ holomorphic functions", Math. Z. 195
  (1987), 197–204, <https://gdz.sub.uni-goettingen.de/id/PPN266833020_0195>: §1, p. 198; §2,
  Proposition 1, p. 199, and Theorem 2, p. 200; §3, Proposition 3, p. 200.
- H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20, Birkhäuser, 1992;
  electronic version on H. Esnault's page, <https://page.mi.fu-berlin.de/esnault/books/esvibuch.pdf>
  (page numbers of the electronic version): the proof of Lemma 5.8, p. 47.
