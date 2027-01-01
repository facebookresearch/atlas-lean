# Estimates for small sections along an effective divisor

This node is still to be broken down. It covers two results that Yuan's proof of his
[inequality for arithmetic volumes](yuan-inequality.md) uses and that have no pages yet.

The first is Moriwaki's small-section Bertini theorem: let $X$ be an integral arithmetic variety,
projective and flat over $\mathbb{Z}$ with smooth generic fibre, and $\bar H$ a hermitian line
bundle that is arithmetically ample in Moriwaki's sense ($H$ relatively ample, the metric of
positive curvature, and every horizontal subvariety of positive height); let $x_1, \dots, x_r$ be
finitely many points with residue fields of positive characteristic, and $Z_m$ **decomposable**
hypersurfaces of the linear systems $|H^m_\infty|$ on the possibly disconnected complex fibre, that
is, sums of pull-backs of hypersurfaces of the linear systems of its connected components (§4,
p. 12; a diagonal in a product of two projective lines is a hypersurface that is not decomposable),
with degrees bounded by a polynomial in $m$. Then for every large $m$ there is $\varphi \in H^0(X,
H^m)$ with $\varphi(x_i) \ne 0$ for all $i$, $\operatorname{div}(\varphi_\infty) \notin Z_m$ and
$\lVert \varphi \rVert_{\sup} < 1$ (Moriwaki, "Arithmetic Bogomolov–Gieseker's inequality",
Theorem 5.3, pp. 17–18, whose proof uses Zhang's bases of small sections of
[arithmetically ample](../arithmetic-ampleness-theorem.md) bundles, Zhang's Corollary 4.8). Yuan
uses it in §2.3.3, pp. 18–20, where the Bertini step avoids the generic points of the bad vertical
components after passing to a multiple, Lipman's resolution serves in arithmetic dimension two, and
Lemma 2.9 perturbs to positive curvature.

The second is the uniform asymptotics of distortion functions, which Yuan quotes from Bouche and
from Tian without proof (Yuan, §2.4.1 and Theorem 2.11, p. 21): let $X$ be a compact complex
manifold, possibly disconnected but with all connected components of the same dimension, with a
smooth positive probability volume form $d\mu$, and let the distortion function of a hermitian line bundle
$\bar{\mathcal{F}}$ be $b(\bar{\mathcal{F}})(z) = |s_1(z)|^2 + \dots + |s_r(z)|^2$ for an
orthonormal basis $s_1, \dots, s_r$ of $\Gamma(\mathcal{F})$ for the $L^2$ norm of $d\mu$. If
$\bar{\mathcal{L}}$ has positive curvature and $d\mu$ is the measure induced by $\bar{\mathcal{L}}$,
then for every hermitian line bundle $\bar{\mathcal{E}}$, $b(\bar{\mathcal{E}} +
N\bar{\mathcal{L}})(z) = \dim \Gamma(\mathcal{E} + N\mathcal{L}) (1 + O(1/N))$ uniformly on $X$ as
$N \to \infty$.

## Expansion


The [normalized curvature volume form](normalized-curvature-volume-form.md) specifies the probability measure in Yuan's asymptotic, and the [distortion function](distortion-function-of-a-hermitian-line-bundle.md) gives the basis-independent definition with respect to that measure. Two theorem pages remain: Moriwaki's small-section Bertini theorem, with its proof in Theorem 5.3 of *Arithmetic Bogomolov–Gieseker's inequality* and its application in Yuan §2.3.3; and the uniform distortion asymptotic for a fixed twist $\bar{\mathcal E}$ with relative error $O(1/N)$, quoted in Yuan's Theorem 2.11. Moriwaki's *Continuity of volumes on arithmetic varieties*, §1.2, quotes the untwisted asymptotic rather than proving the fixed-twist result. The [remaining estimates](small-sections-along-a-divisor-proof/README.md) include the [distortion bound for a twisted difference](small-sections-along-a-divisor-proof/distortion-bound-for-a-twisted-difference-of-positive-line-bundles.md) and the [effective distortion estimate](small-sections-along-a-divisor-proof/effective-distortion-estimate-for-a-difference-of-positive-line-bundles.md); Yuan's Proposition 2.13 is a case of [Gromov's inequality](../gromov-inequality.md).

## Depends on

- [Positivity of hermitian line bundles](../positivity-of-hermitian-line-bundles.md)
- [Normalized curvature volume form](normalized-curvature-volume-form.md)
- [Distortion function of a hermitian line bundle](distortion-function-of-a-hermitian-line-bundle.md)

## Proof depends on

- [Gromov's inequality](../gromov-inequality.md), for Yuan's Proposition 2.13
- [Arithmetic Hilbert–Samuel theorem](../arithmetic-hilbert-samuel-theorem.md), on the horizontal
  components, in Yuan's Lemmas 2.15–2.16
- [Arithmetic ampleness theorem](../arithmetic-ampleness-theorem.md), for Zhang's Corollary 4.8, the bases
  of small sections in the proof of Moriwaki's Theorem 5.3
- [Bases of strictly small sections with a fixed twist](../bases-of-strictly-small-sections.md), for the
  steps of Zhang's proof of these bases
- [Sup and $L^2$ arithmetic Euler characteristics agree to lower order](small-sections-along-a-divisor-proof/sup-and-l2-euler-characteristics-agree-to-lower-order.md)
- [Distortion bound for a twisted difference of positive line bundles](small-sections-along-a-divisor-proof/distortion-bound-for-a-twisted-difference-of-positive-line-bundles.md)
- [Euler characteristic comparison along a small section](small-sections-along-a-divisor-proof/euler-characteristic-comparison-along-a-small-section.md)
- [Quotient and subspace Euler characteristics along a horizontal divisor](small-sections-along-a-divisor-proof/quotient-and-subspace-euler-characteristics-along-a-horizontal-divisor.md)
- [Euler characteristic along a prime divisor of a small section](small-sections-along-a-divisor-proof/euler-characteristic-along-a-prime-divisor-of-a-small-section.md)
- [Euler characteristic difference and the mixed intersection](small-sections-along-a-divisor-proof/euler-characteristic-difference-and-the-mixed-intersection.md)
- [$L^2$ norms under restriction to a submanifold](small-sections-along-a-divisor-proof/l2-norms-under-restriction-to-a-submanifold.md)
- [$L^2$ norms controlled on an open set](small-sections-along-a-divisor-proof/l2-norms-controlled-on-an-open-set.md)
- [Effective distortion estimate for a difference of positive line bundles](small-sections-along-a-divisor-proof/effective-distortion-estimate-for-a-difference-of-positive-line-bundles.md)
- [Volume ratio along a small section](small-sections-along-a-divisor-proof/volume-ratio-along-a-small-section.md)

## Sources

- X. Yuan, "Big line bundles over arithmetic varieties", Invent. Math. 173 (2008), 603–649,
  arXiv:math/0612424 (version 2), <https://arxiv.org/abs/math/0612424v2>: Corollary 2.7 (2), §2.3.3
  with Lemma 2.9, pp. 18–20; Theorem 2.10, p. 21, with its proof, p. 23; Theorem 2.11 (distortion
  functions), p. 21; Propositions 2.12–2.14, pp. 22–25; Lemmas 2.15–2.16, pp. 25–29.
- A. Moriwaki, "Continuity of volumes on arithmetic varieties", J. Algebraic Geom. 18 (2009),
  407–457, arXiv:math/0612269 (version 2), <https://arxiv.org/abs/math/0612269v2>: Corollary 1.1.3,
  Lemma 1.1.4, Theorem 1.2.1 and Corollary 1.2.2, pp. 8–12.
- A. Moriwaki, "Arithmetic Bogomolov–Gieseker's inequality", arXiv:alg-geom/9307004 (version 1),
  <https://arxiv.org/abs/alg-geom/9307004v1>: introduction, p. 2; §4 (decomposable hypersurfaces),
  Theorem 4.2 and Corollary 4.3, p. 12; Theorem 5.3 with its proof, pp. 17–18.
