# Isogeny degrees from last minima

Let $K$ be a field of characteristic zero and let $A$, $A'$ and $A_1, \dots, A_t$ be
[abelian varieties](../abelian-schemes/abelian-scheme.md) over $K$, with integers $n_1, \dots, n_t \ge 1$, such that
each $A_i$ is simple over $K$, $A_i$ and $A_j$ are not isogenous over $K$ for $i \ne j$, and $A$, $A'$
and $A'' = \prod_{i=1}^t A_i^{n_i}$ are isogenous over $K$. Put $g_i = \dim A_i$, $d_i =
\operatorname{rk}_\mathbb{Z} \operatorname{End}_K(A_i)$ and $g = \dim A = \sum_{i=1}^t n_i g_i$. For
an abelian variety $C$ over $K$ let $Z(C) = (C \times \widehat C)^4$, with $\widehat C$ the
[dual abelian variety](../rigidity-line-bundles-and-duality/dual-abelian-variety.md). Fix principal polarizations of $Z(A)$, $Z(A')$
and $Z(A_i)$ over $K$, which exist by [Zarhin's trick](../rigidity-line-bundles-and-duality/zarhin-trick.md), give $Z(A'') \simeq
\prod_{i=1}^t Z(A_i)^{n_i}$ the product polarization, and let

$$\Lambda = \Lambda\bigl(\operatorname{Hom}_K(Z(A''), Z(A))\bigr), \quad \Lambda' =
\Lambda\bigl(\operatorname{Hom}_K(Z(A''), Z(A'))\bigr), \quad \Lambda_i =
\Lambda\bigl(\operatorname{End}_K(Z(A_i))\bigr)$$

be the last minima for the [Rosati metrics](rosati-metric-on-homomorphism-lattices.md) of these principal
polarizations. Fix also ample invertible sheaves $L_i$ on $A_{i, \bar K}$ and $\widehat L_i$ on
$\widehat A_{i, \bar K}$, over an algebraic closure $\bar K$ of $K$, whose
[polarizations](../rigidity-line-bundles-and-duality/polarization.md) $\phi_{L_i}$ and $\phi_{\widehat L_i}$ are defined over $K$ and
such that $\phi_{L_i} \circ \phi_{\widehat L_i}$ is multiplication by an integer, and put

$$V_i = \operatorname{vol}(\operatorname{End}_K A_i), \qquad W_i = \Bigl(\frac{h^0(A_i,
L_i)}{h^0(\widehat A_i, \widehat L_i)}\Bigr)^{d_i / 2g_i}
\operatorname{vol}\bigl(\operatorname{Hom}_K(A_i, \widehat A_i)\bigr),$$

and let $\widehat W_i$ be the quantity obtained from $W_i$ by exchanging $A_i$ and $\widehat A_i$.
Here $h^0(A_i, L_i) = (\deg \phi_{L_i})^{1/2}$ and $h^0(\widehat A_i, \widehat L_i) = (\deg
\phi_{\widehat L_i})^{1/2}$ depend only on the polarizations, and the covolumes in $W_i$ and
$\widehat W_i$ are for the Rosati metrics of the polarizations $\phi_{L_i}$ and $\phi_{\widehat
L_i}$. Gaudron and Rémond identify a polarization with an ample sheaf that defines it (p. 2064).
Then:

1. There is an [isogeny](../isogenies-of-abelian-schemes.md) $A \to A''$ defined over $K$ of degree
   at most

    $$(16g)^{2g}\, \Lambda^{4g} \prod_{i=1}^t V_i^{\,g_i n_i \min(2n_i, 4)}\,
    \widehat W_i^{\,2 g_i n_i / d_i}.$$

2. There is a pair of isogenies $\varphi_1 \colon A \to A'$ and $\varphi_2 \colon A' \to A$ defined
   over $K$ with

    $$\max(\deg \varphi_1, \deg \varphi_2) \le (16g)^{4g}\, (\Lambda \Lambda')^{4g} \prod_{i=1}^t
    \Lambda_i^{8 n_i^2 g_i d_i}.$$

3. For every $1 \le i \le t$ and all real numbers $a, b, c \ge 0$,

    $$V_i^{\,a}\, W_i^{\,b}\, \widehat W_i^{\,c} \le \Lambda_i^{4 d_i \max(a/2, b, c)}.$$

Item 1 is Gaudron and Rémond's Proposition 6.2, item 2 their Proposition 6.3 (3) and item 3 their
Lemme 6.1. Here $V_i$ is an ordinary covolume, while $W_i$ and $\widehat W_i$ are covolumes
multiplied by ratios of the dimensions $h^0$ for the auxiliary polarizations; the right-hand sides
of items 2 and 3 do not involve them.

Combining items 1 and 3, with $a = g_i n_i \min(2n_i, 4)$, $b = 0$ and $c = 2 g_i n_i / d_i$, so
that $\max(a/2, c) \le 2 g_i n_i^2$, and using $\Lambda_i \ge 1$ (p. 2070), gives an isogeny $A \to
A''$ defined over $K$ of degree at most $(16g)^{2g}\, \Lambda^{4g} \prod_{i=1}^t \Lambda_i^{8 n_i^2
g_i d_i}$. This combined bound is derived here; the paper does not display it. Gaudron and Rémond
use item 1 for the height of $A''$ in the last step of the isogeny estimate (Lemme 9.4, p. 2100),
noting that Proposition 6.2 gives a bound smaller than the final bound of their §6,
$(10g)^{5g} (\Lambda \Lambda')^{4g} \prod_i \Lambda_i^{8 n_i^2 g_i d_i}$.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the product $v(A, B) = \operatorname{vol}(\operatorname{Hom}_K(A, B))\,
  \operatorname{vol}(\operatorname{Hom}_K(B, A))$, an integer $\ge 1$ that does not depend on the
  polarizations, and in particular $\operatorname{vol}(\operatorname{End}_K(A)) \ge 1$, which does
  not depend on the polarization of $A$ (Proposition 2.9, p. 2067), with the volumes of Corollaire
  2.10 (p. 2068); a single covolume $\operatorname{vol}(\operatorname{Hom}_K(A, B))$ does depend on
  the polarizations;
- the bound $\deg \varphi \le \frac{|\varphi|^{2g}}{(2g)^g} \frac{h^0(A, L)}{h^0(B, M)}$
  (Proposition 2.11, pp. 2068–2069, after Masser and Wüstholz);
- Minkowski's first and second theorems in the weak form of Lemme 3.1 (pp. 2069–2070, after
  Martinet's *Perfect lattices in Euclidean spaces*, Theorem 2.6.8), whose first inequality is
  [Minkowski's bound for the first minimum](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/first-minimum-le-sqrt-finrank-mul-covolu.md);
- the avoidance lemma 3.2 (p. 2070), which gives an isogeny of degree at most $(2g)^g \frac{h^0(A,
  L)}{h^0(B, M)} \Lambda(\operatorname{Hom}_K(A, B))^{2g}$ from the [Siegel avoidance lemma of
  Gaudron and Rémond](siegel-avoidance-for-lattices.md) (*Lemmes de Siegel d'évitement*, Théorème 1.1);
- the isogeny theorem for simple abelian varieties (Proposition 4.1 (1), pp. 2072–2073);
- the class index lemma and the isogenies between an abelian subvariety of $A^N$ and a power of $A$
  (Lemmes 4.8 and 5.3, Proposition 5.4, pp. 2079–2083, after Masser and Wüstholz, *Factorization
  estimates*, and Reiner's *Maximal orders*);
- the proof of item 3 (Lemme 6.1, p. 2084): $V_i \ge 1$ (Proposition 2.9), $W_i, \widehat W_i \ge
  1$ (Proposition 4.1 (1)), $V_i^2 W_i \widehat W_i = \operatorname{vol}(\operatorname{End}_K
  Z(A_i))^{1/16}$ (Corollaire 2.10), and the bound [$\operatorname{vol}(\Gamma) \le
  \Lambda(\Gamma)^n$](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/covolume-le-last-minimum-pow.md) for a lattice of rank $n$, from
  Hadamard's inequality.

## Depends on

- [Rosati metric on lattices of homomorphisms](rosati-metric-on-homomorphism-lattices.md), for the last
  minima $\Lambda$, $\Lambda'$ and $\Lambda_i$
- [Zarhin's trick](../rigidity-line-bundles-and-duality/zarhin-trick.md), for the principal polarizations of $Z(A)$, $Z(A')$ and
  $Z(A_i)$
- [Dual abelian variety](../rigidity-line-bundles-and-duality/dual-abelian-variety.md), for $\widehat C$
- [Isogenies of abelian schemes](../isogenies-of-abelian-schemes.md), for isogenies and their degree
- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties over $K$
- [Polarization](../rigidity-line-bundles-and-duality/polarization.md), for the auxiliary polarizations $L_i$ and $\widehat L_i$

## Proof depends on


- [Rosati metric on lattices of homomorphisms](rosati-metric-on-homomorphism-lattices.md), for the lattices
  of homomorphisms with their Rosati metrics
- [Zarhin's trick](../rigidity-line-bundles-and-duality/zarhin-trick.md), for the principal polarizations, which make the bounds
  independent of the polarizations of $A$ and $A'$
- [The covolume of a lattice is at most a power of its last
  minimum](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/covolume-le-last-minimum-pow.md), for $\operatorname{vol}(\Gamma) \le
  \Lambda(\Gamma)^n$ in item 3 (Lemme 6.1)
- [Siegel avoidance in a normed lattice](siegel-avoidance-for-lattices.md)
- [Real powers of a base at least one are nondecreasing in the exponent](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-le-rpow-of-exponent-le.md)

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108,
  <https://doi.org/10.1215/00127094-2782528>: §6, pp. 2083–2089 (the setting, pp. 2083–2084; Lemme
  6.1 and Proposition 6.2, p. 2084, with the proof of Proposition 6.2, pp. 2084–2085; Proposition
  6.3 (3), p. 2086, with its proof, p. 2087; the final bound of §6, p. 2089); §§2–5 for the lemmas
  of the expansion: Propositions 2.9 and 2.11 and Corollaire 2.10, pp. 2067–2069, Lemmes 3.1 and 3.2,
  pp. 2069–2070, Proposition 4.1, pp. 2072–2073, Lemme 4.8, p. 2079, Lemme 5.3, p. 2082, Proposition 5.4,
  p. 2083; and Lemme 9.4, p. 2100.
- É. Gaudron and G. Rémond, *Lemmes de Siegel d'évitement*, Acta Arith. 154 (2012), 125–136,
  <https://doi.org/10.4064/aa154-2-2>: Théorème 1.1, as cited by Gaudron and Rémond, *Polarisations
  et isogénies*, p. 2070 (not read).
