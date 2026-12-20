# Abelian subvariety of bounded degree from the period theorem

Let $k$ be a number field, with algebraic closure $\bar k$. For an
[abelian variety](../abelian-schemes/abelian-scheme.md) $B$ over $k$, write $B$, up to isogeny over $\bar k$, as
$\prod_{i=1}^t B_i^{r_i}$ with $B_i$ simple over $\bar k$ and pairwise non-isogenous, and put

$$\nu(B) = \sum_{i=1}^t \frac{2 (\dim B_i)^2}{\operatorname{rk}_\mathbb{Z}
\operatorname{End}_{\bar k}(B_i)},$$

which depends only on the isogeny class of $B$ over $\bar k$. For an abelian variety $C$ over $k$,
let $Z(C) = (C \times \widehat C)^4$, with $\widehat C$ the
[dual abelian variety](../rigidity-line-bundles-and-duality/dual-abelian-variety.md), which has a principal polarization over $k$ by
[Zarhin's trick](../rigidity-line-bundles-and-duality/zarhin-trick.md).

Let $A$ and $B$ be abelian varieties over $k$ of dimensions $g$ and $b$, and fix principal
polarizations of $Z(A)$ and $Z(B)$ over $k$. Let $Z = Z(A) \times Z(B)^{128b}$, with the product
principal polarization, and let $p \colon Z \to Z(A)$ and $q_j \colon Z \to Z(B)$, $1 \le j \le
128b$, be the projections. Suppose that $A$ is simple over $k$, that $g \le b$, and that all
endomorphisms of $A \times B$ are defined over $k$. Then there is an abelian subvariety $H$ of $Z$
such that

1. $p(H) = Z(A)$;
2. for every $f \in \operatorname{Hom}_k(Z(A), Z(B))$ there are integers $\ell \in \mathbb{N}
   \setminus \{0\}$ and $m_1, \dots, m_{128b} \in \mathbb{Z}$ with $H \subset \operatorname{Ker}
   \bigl(\ell f \circ p + \sum_{j=1}^{128b} m_j q_j\bigr)$;
3. the degree of $H$ for the polarization of $Z$ is at most

    $$\Bigl( (8b)^{64 b^2} [k : \mathbb{Q}] \max\bigl(1, h_F(A), h_F(B), \log [k :
    \mathbb{Q}]\bigr)^2 \Bigr)^{8 \nu(B)},$$

    where $h_F$ is the [stable Faltings height](../stable-faltings-height/faltings-height.md).

Together with the [bound for the last minimum from an abelian
subvariety](last-minimum-from-an-abelian-subvariety.md), this bounds the last minimum of
$\operatorname{Hom}_k(Z(A), Z(B))$.

## Expansion

Check the following points against Proposition 8.2 and its proof in the source below, and link
any missing prerequisites:

- the existence of an abelian subvariety $H$ over $k$ associated with the
  [eight product periods](norm-bound-for-eight-product-periods.md) that satisfies items 1 and 2
  with the same $H$ for every $f$;
- the hypotheses of the [numerical degree bound](../../../Analysis/inequalities/logarithmic-inequalities/solving-x-u-v-log-x/le-of-le-mul-add-log.md)
  for $x = (\deg H)^{1/\dim H}$ and the exponent $8\nu(B)$ in item 3. Account also for the case
  $\operatorname{Hom}_k(Z(A), Z(B)) = 0$.

## Depends on

- [Stable Faltings height](../stable-faltings-height/faltings-height.md)
- [Zarhin's trick](../rigidity-line-bundles-and-duality/zarhin-trick.md), for the principal polarizations of $Z(A)$ and $Z(B)$
- [Dual abelian variety](../rigidity-line-bundles-and-duality/dual-abelian-variety.md), for $\widehat C$
- [Polarization](../rigidity-line-bundles-and-duality/polarization.md), for principal and product polarizations
- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$
- [Base change of an abelian variety along a field extension](../stable-faltings-height/field-base-change.md),
  for $B_{\bar k}$
- [Quotient of an abelian variety by an abelian subvariety](../rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md),
  for the definition of an abelian subvariety over $k$
- [Rosati metric on lattices of homomorphisms](rosati-metric-on-homomorphism-lattices.md), for the groups
  of homomorphisms and the ranks of the endomorphism rings
- [The degree ratio of a polarized abelian variety](period-theorem-proof/degree-ratio.md), for
  the degree of a subvariety with respect to a polarization
- [Poincaré's complete reducibility theorem](complete-reducibility/poincare-reducibility.md), for the decomposition of
  $B$, up to isogeny over $\bar k$, into powers of simple abelian varieties

## Proof depends on

- [Gaudron–Rémond period theorem](period-theorem-proof/period-theorem.md), for the degree of $H$
- [Autissier's matrix lemma](autissier-matrix-lemma-proof/matrix-lemma.md), with $\varepsilon = 1/8$, for the norms
  of the eight periods (Lemme 8.4)
- [Faltings height of an abelian subvariety](../stable-faltings-height/faltings-height-of-abelian-subvariety.md),
  for $h_F(H) \le h_F(Z) + \log h^0(H, N) + \frac{3}{2} \dim H^\perp$
- [Raynaud's estimate for the Faltings height under
  isogeny](../stable-faltings-height/raynaud-isogeny-estimate/isogeny-height-estimate.md), items 2 and 3, for
  $h_F(Z(A)) = 8 h_F(A)$ and $h_F(Z) = 8 h_F(A) + 2^{10} b\, h_F(B)$
- [Avoidance and essential minima](period-theorem-proof/essential-minimum.md), for the essential
  minimum in the period theorem
- [Orthogonal abelian subvariety and the addition isogeny](period-theorem-proof/orthogonal-abelian-subvariety.md),
  for $H^\perp$
- [Line bundles on abelian varieties](../rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md),
  items 2 and 3, for Riemann–Roch and vanishing on $H$
- [Transference bound for the period lattice of a polarized abelian variety](period-lattice-transference-bound.md)
- [Dimension bound from generating periods and the isogeny invariant](dimension-bound-from-generating-periods-and-isogeny-invariant.md)
- [Eight short periods determine the Zarhin product of a simple abelian variety](eight-short-periods-determine-zarhin-product.md)
- [Norm bound for the eight product periods in the Zarhin product](norm-bound-for-eight-product-periods.md)
- [The degree bound of the period theorem construction](../../../Analysis/inequalities/logarithmic-inequalities/solving-x-u-v-log-x/le-of-le-mul-add-log.md)
- [The degree bound with $c_1(b) c_2(b)$](../../../Analysis/inequalities/logarithmic-inequalities/solving-x-u-v-log-x/le-c-mul-c-mul-of-le-mul-add-log.md)
- [An elementary inequality for $x \le u(v + \log x)$](../../../Analysis/inequalities/logarithmic-inequalities/le-two-mul-mul-log-add-of-le-mul-add-log.md)

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108,
  <https://doi.org/10.1215/00127094-2782528>: §8, pp. 2091–2097: the invariant $\nu$, p. 2091;
  Lemme 8.1, pp. 2091–2092; Proposition 8.2, pp. 2092–2093; Lemmes 8.3 and 8.4, pp. 2093–2094; the
  proof of Proposition 8.2 with Lemme 8.5, pp. 2095–2097; $Z(C) = (C \times \widehat C)^4$,
  Corollaire 2.10, p. 2068; Corollaire 3.6, p. 2072.
