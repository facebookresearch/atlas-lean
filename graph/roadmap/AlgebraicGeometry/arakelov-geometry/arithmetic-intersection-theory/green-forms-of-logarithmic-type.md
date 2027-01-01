# Green forms of logarithmic type and the star product

This node is still to be broken down: the statements below are precise, but their proofs are not.

Let $X$ be a smooth quasi-projective complex variety and $Y \subset X$ a closed analytic subset
containing no irreducible component of $X$. A smooth form $\eta$ on $X \setminus Y$ is of
*logarithmic type* along $Y$ if there are a projective morphism $\pi \colon \tilde X \to X$ from a
smooth variety, smooth over $X \setminus Y$, such that $\pi^{-1}(Y)$ is a divisor with normal
crossings, and a smooth form $\varphi$ on $\tilde X \setminus \pi^{-1}(Y)$ with $\eta = \pi_*
\varphi$, such that near every point of $\tilde X$ there are local coordinates $z_1, \dots, z_m$ in
which $\pi^{-1}(Y)$ is $z_1 \cdots z_k = 0$ and $\varphi = \sum_{i=1}^k \alpha_i \log |z_i|^2 +
\beta$ with smooth $\partial$- and $\bar\partial$-closed forms $\alpha_i$ and a smooth form $\beta$.
Such a form is locally integrable on $X$. For $Y$ irreducible of codimension $p > 0$, a *Green form
of logarithmic type* for $Y$ is a smooth real $(p-1, p-1)$-form $g_Y$ on $X \setminus Y$ of
logarithmic type along $Y$ such that $dd^c [g_Y] + \delta_Y$ is smooth; for example $-\log \lVert s
\rVert^2$ for $Y = \operatorname{div}(s)$, $p = 1$.

1. (Gillet–Soulé, Theorem 1.3.5.) Every closed irreducible subvariety $Y \subset X$ of positive
   codimension has a Green form of logarithmic type.
2. (Star product, Gillet–Soulé 2.1.3–2.1.4 and 2.2.9–2.2.11.) Let $g_Y$ be a Green form of
   logarithmic type for a cycle $Y$ of codimension $p$, put $\omega_Y = \delta_Y + dd^c g_Y$, and
   let $Z$ be a cycle of codimension $q$ with Green current $g_Z$ whose components are not contained
   in $|Y|$. For each component $Z_j$ choose a resolution of singularities $\tilde Z_j \to Z_j$, let
   $\psi_j \colon \tilde Z_j \to X$ be its composite with the inclusion, and put $g_Y \wedge
   \delta_{Z_j} = \psi_{j*} [\psi_j^* g_Y]$. Then $g_Y * g_Z = g_Y \wedge \delta_Z + \omega_Y \wedge
   g_Z$, and when $Y$ and $Z$ intersect properly $dd^c (g_Y * g_Z) + \delta_{Y \cdot Z} = \omega_Y
   \wedge \omega_Z$. When $Y$ and $Z$ intersect properly, the class of $g_Y * g_Z$ modulo
   $\operatorname{im} \partial + \operatorname{im} \bar\partial$ depends only on the classes of
   $g_Y$ and $g_Z$, and $g_Y * g_Z = g_Z * g_Y$ on these classes (Gillet–Soulé 2.2.9–2.2.11;
   Bost–Gillet–Soulé, Proposition–Definition 1.3.1 (ii) and Theorem 1.3.2 (i)). The one-sided
   condition that no component of $Z$ lies in $|Y|$ does not suffice: for a line $Y$ contained in a
   plane $Z$, $g_Y * g_Z$ is defined but $g_Z * g_Y$ is not.
3. (Associativity.) For cycles $Y$, $Z$, $W$ intersecting properly, pairwise and all together, $g_Y *
   (g_Z * g_W) = (g_Y * g_Z) * g_W$ modulo $\operatorname{im} \partial + \operatorname{im}
   \bar\partial$: Gillet and Soulé prove this when $X$ is projective (Theorem 2.2.14), Bost, Gillet
   and Soulé for smooth quasi-projective $X$ (Theorem 1.3.2 (ii)).
4. (Gillet–Soulé, Theorem 1.2.2 (i)–(ii), 1.2.3 and Lemma 1.2.4.) Let $M$ be a complex manifold, and
   let $\widetilde{A}^{p,q}(M)$ and $\widetilde{\mathcal{D}}^{p,q}(M)$ be the smooth forms and the
   currents of type $(p, q)$ on $M$ modulo $\operatorname{im} \partial + \operatorname{im}
   \bar\partial$. A current $\gamma$ with $\partial\bar\partial\gamma$ smooth is $\gamma = \omega +
   \partial\alpha + \bar\partial\beta$ with $\omega$ smooth and currents $\alpha$, $\beta$, and a
   smooth form $\omega = \partial u + \bar\partial v$ with currents $u$, $v$ is $\partial\alpha +
   \bar\partial\beta$ with smooth forms $\alpha$, $\beta$. Hence $\widetilde{A}^{p,q}(M) \to
   \widetilde{\mathcal{D}}^{p,q}(M)$ is injective, and any two Green currents for an analytic cycle
   $Y$ of codimension $p$ on $M$, classes $g \in \widetilde{\mathcal{D}}^{p-1,p-1}(M)$ of real
   currents with $dd^c g + \delta_Y$ smooth, differ by an element of $\widetilde{A}^{p-1,p-1}(M)$.

## Depends on

- [Dolbeault complex and cohomology](../../hodge-theory/kahler-hodge-theory/dolbeault-complex-and-cohomology.md),
  for forms of type $(p,q)$ and the operators $\partial$ and $\bar\partial$
- [Currents of integration and the support theorems](../../birational-geometry/l2-extension-and-currents/currents-of-integration.md),
  for currents on complex manifolds, proper push-forwards and integration over the regular locus
  of an analytic set
- [Poincaré–Lelong formula](../../birational-geometry/l2-extension-and-currents/poincare-lelong-formula.md),
  for the normalization $dd^c = \frac{i}{2\pi}\partial\bar\partial$ and the norm of a meromorphic
  section $s$ of a holomorphic line bundle with a smooth hermitian metric
- [Chow groups with supports and their products](chow-groups-with-supports.md), for cycles of given
  codimension and the intersection multiplicities in $Y \cdot Z$ for properly intersecting cycles
- [Resolution of singularities of quasi-projective varieties](../../birational-geometry/resolution-of-singularities/resolution-of-singularities-of-quasi-projective-varieties.md),
  for the resolutions $\psi_j$ in the definition of the star product

## Proof depends on

- [Currents of integration and the support theorems](../../birational-geometry/l2-extension-and-currents/currents-of-integration.md),
  for local finiteness of the volume of the regular locus and closedness of the integration current
- [Poincaré–Lelong formula](../../birational-geometry/l2-extension-and-currents/poincare-lelong-formula.md),
  for the Green equation of $-\log \lVert s \rVert^2$ in codimension one
- [Blow-ups along smooth centres and total transforms](../../birational-geometry/resolution-of-singularities/blow-ups-along-smooth-centres.md),
  for smoothness of the blow-up and its exceptional divisor in the smooth-centre case of item 1
- [Principalization of ideal sheaves in characteristic zero](../../birational-geometry/resolution-of-singularities/principalization-of-ideal-sheaves.md),
  for a modification with normal crossing support over $Y$ in item 1
- [Resolution of singularities of quasi-projective varieties](../../birational-geometry/resolution-of-singularities/resolution-of-singularities-of-quasi-projective-varieties.md),
  for resolution of the projective closure in item 1
- [The $\partial\bar\partial$-lemma](../../hodge-theory/kahler-hodge-theory/frolicher-degeneration-and-ddbar-lemma.md),
  for exact closed forms of pure type on a smooth projective compactification in item 1

## Expansion

A good expansion separates the following definitions and results:

- **Logarithmic type.** The local normal crossing expression and the push-forward of forms by
  integration along the smooth fibres over $X \setminus Y$; the local integrability and
  functoriality of forms of logarithmic type (Gillet–Soulé 1.3.3–1.3.4).
- **Green forms.** The Green equation for the current of a locally integrable form; existence in
  item 1 for smooth $Y$ in projective $X$ with surjective restriction maps on cohomology, and
  existence for arbitrary closed irreducible $Y$ of positive codimension in smooth quasi-projective
  $X$ (Gillet–Soulé 1.3.6–1.3.9).
- **Star product of representatives.** Local integrability of $\psi_j^* g_Y$ and independence of
  $g_Y \wedge \delta_Z$ from the resolutions under the one-sided condition on the components of
  $Z$ in item 2; the Green equation for $Y \cdot Z$ under the stronger hypothesis of proper
  intersection.
- **Star product on classes.** Independence of representatives and commutativity for properly
  intersecting pairs in item 2, and associativity for triples meeting properly both pairwise and
  jointly in item 3 (Gillet–Soulé §§2.1–2.2; Bost–Gillet–Soulé §1.3).
- **Forms and currents on a complex manifold.** The comparison of the $d$-, $\partial$- and
  $\bar\partial$-cohomology of currents and of smooth forms (Gillet–Soulé, proof of Theorem 1.2.2).
  Item 4 has three distinct conclusions: existence of a smooth representative for $\gamma$ when
  $\partial\bar\partial\gamma$ is smooth, injectivity of the map on quotients, and existence of
  a smooth representative for the difference of two Green currents for the same cycle.

## Sources

- H. Gillet and C. Soulé, "Arithmetic intersection theory", Publ. Math. IHÉS 72 (1990), 93–174,
  <http://www.numdam.org/item/PMIHES_1990__72__93_0/>: Theorem 1.2.2 (i) and (ii), p. 101, with its
  proof, pp. 101–102, 1.2.3, p. 102, and Lemma 1.2.4 (Green currents), pp. 102–103; Definition 1.3.2
  and 1.3.3–1.3.4 (forms of logarithmic type), pp. 103–105; 1.3.5 (Green forms of logarithmic type)
  and Theorem 1.3.5, p. 106, with its proof 1.3.6–1.3.9, pp. 106–109; 2.1.3 and Theorem 2.1.4 (star
  product), pp. 111–113; Corollaries 2.2.9–2.2.11 and Theorem 2.2.14, pp. 121–123.
- J.-B. Bost, H. Gillet and C. Soulé, "Heights of projective varieties and positive Green forms", J.
  Amer. Math. Soc. 7 (1994), 903–1027,
  <https://doi.org/10.1090/S0894-0347-1994-1260106-X>:
  Proposition-Definition 1.3.1 and Theorem 1.3.2, pp. 919–920.
