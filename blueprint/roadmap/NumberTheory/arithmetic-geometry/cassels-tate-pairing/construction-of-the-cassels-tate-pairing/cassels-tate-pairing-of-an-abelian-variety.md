# The Cassels–Tate pairing of an abelian variety

Let $K$ be a number field, $\bar K$ an algebraic closure, $A$ an
[abelian variety](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md) over $K$ and $A^\vee$ its
[dual abelian variety](../../../../AlgebraicGeometry/abelian-varieties/dual-abelian-variety.md). Let $\text{Ш}(K, A)$ and
$\text{Ш}(K, A^\vee)$ be the Shafarevich–Tate groups, the classes in $H^1(G_K, A(\bar K))$ and
$H^1(G_K, A^\vee(\bar K))$ that vanish in $H^1(G_v, A(\bar K_v))$ and $H^1(G_v, A^\vee(\bar K_v))$ at every place
$v$, the localization being restriction to a decomposition group $G_v$ followed by the extension of coefficients
$A(\bar K) \subseteq A(\bar K_v)$, as in [The Shafarevich–Tate and Selmer groups of an abelian variety](../selmer-and-shafarevich-tate-groups-of-abelian-varieties/selmer-and-shafarevich-tate-groups.md).
Cochains are continuous inhomogeneous cochains, the group law of $\bar K^\times$ is written additively, and for a
global cochain $\alpha$ its restriction to $G_v$ is written $\alpha_v$.

The **Cassels–Tate pairing** is the map

$$\langle\,,\rangle \colon \text{Ш}(K, A) \times \text{Ш}(K, A^\vee) \to \mathbb{Q}/\mathbb{Z}$$

defined as follows (the Weil pairing definition). Let $a \in \text{Ш}(K, A)$ and $a' \in \text{Ш}(K, A^\vee)$, and
choose $m \ge 1$ killing both. Let $e_m \colon A[m] \times A^\vee[m] \to \bar K^\times$ be the
[Weil pairing through a Poincaré divisor](weil-pairing-through-a-poincare-divisor.md), as Poonen and
Stoll define it in §12.2, the inverse of Lang's (their footnote 21), and let $\vee$ be the cup product of cochains that
$e_m$ induces.

1. Choose cocycles $\tau \in Z^1(G_K, A[m])$ and $\tau' \in Z^1(G_K, A^\vee[m])$ whose classes map to $a$ and $a'$ under
   the maps induced by $A[m] \subseteq A(\bar K)$ and $A^\vee[m] \subseteq A^\vee(\bar K)$, which are onto
   $H^1(G_K, -)[m]$ by the Kummer sequences.
2. Choose a cochain $\sigma \in C^1(G_K, A[m^2])$ with $m\sigma = \tau$. Then $d\sigma$ takes values in $A[m]$, and
   $d\sigma \vee \tau'$ is a $3$-cocycle with values in $\bar K^\times$. As $H^3(G_K, \bar K^\times) = 0$, there is
   $\bar\varepsilon \in C^2(G_K, \bar K^\times)$ with $d\sigma \vee \tau' = d\bar\varepsilon$.
3. For each place $v$, since the image of $a$ in $H^1(G_v, A(\bar K_v))$ is zero, choose
   $\beta_v \in A(\bar K_v)$ with $d\beta_v$ equal to the image of $\tau_v$, choose $Q_v \in A(\bar K_v)$ with
   $mQ_v = \beta_v$, and let $\rho_v = dQ_v \in Z^1(G_v, A[m^2])$. Then $\sigma_v - \rho_v$ takes values in $A[m]$, and

    $$\bar\gamma_v = (\sigma_v - \rho_v) \vee \tau'_v - \bar\varepsilon_v \in C^2(G_v, \bar K_v^\times)$$

    is a $2$-cocycle, whose class is an element $\bar c_v$ of $\mathrm{Br}(K_v) = H^2(G_v, \bar K_v^\times)$.
4. $\langle a, a' \rangle = \sum_v \mathrm{inv}_v(\bar c_v)$, where $\mathrm{inv}_v \colon \mathrm{Br}(K_v) \to \mathbb{Q}/\mathbb{Z}$ is the
   local invariant map.

All but finitely many $\bar c_v$ vanish, for suitable local choices. The cochains $\sigma$, $\tau'$ and
$\bar\varepsilon$ are continuous, so they factor through $\operatorname{Gal}(L/K)$ for a finite Galois extension $L$ of
$K$ and take finitely many values; take $L$ to contain also the values of $\bar\varepsilon$ and the finitely many values
of $e_m$ on $A[m] \times A^\vee[m]$. Let $T$ be the finite set of places consisting of the archimedean places, the
places of bad reduction of $A$, the places above the primes dividing $m$, the places ramified in $L$, and the places
at which some value of $\bar\varepsilon$ or of $e_m$ is not a unit. For $v \notin T$, $a$ is unramified at $v$, $\beta_v$ and
$Q_v$ may be chosen in $A(K_v^{\mathrm{un}})$, and then $\bar\gamma_v$ is inflated from a $2$-cocycle of the Galois group
of a finite unramified extension $L'_w/K_v$ with values in the units $U_{L'_w}$: the term $(\sigma_v - \rho_v) \vee \tau'_v$
takes values among the values of $e_m$, and $\bar\varepsilon_v$ among those of $\bar\varepsilon$, all units at $v$. As $H^2(\operatorname{Gal}(L'_w/K_v), U_{L'_w}) = 0$ for an
unramified extension, $\bar c_v = 0$.

The choice of $Q_v$ in $A(K_v^{\mathrm{un}})$ uses that multiplication by $m$ is surjective on $A(K_v^{\mathrm{un}})$ for
$v \notin T$, by four steps. Let $R$ be the ring of integers of $K_v$, $R^{\mathrm{un}}$ its integral closure in
$K_v^{\mathrm{un}}$, $k^s$ a separable closure of the residue field, and $\mathcal{A}$ the Néron model of $A$ over $R$, whose
closed fibre $\mathcal{A}_0$ is an abelian variety. (1) The reduction map $\mathcal{A}(R^{\mathrm{un}}) \to \mathcal{A}_0(k^s)$
is surjective, and $\mathcal{A}(R^{\mathrm{un}}) = A(K_v^{\mathrm{un}})$. (2) Multiplication by $m$ on $\mathcal{A}_0$ is an
isogeny, so it is surjective on $\mathcal{A}_0(k^s)$, as $k^s$ is an algebraic closure of the finite residue field.
(3) The kernel of the reduction map is uniquely $m$-divisible, as $m$ is not divisible by the residue characteristic.
(4) The snake lemma for multiplication by $m$ on $0 \to \ker \to \mathcal{A}(R^{\mathrm{un}}) \to \mathcal{A}_0(k^s) \to 0$
gives the surjectivity. No source cited here states step 3.

The value does not depend on the choices made, nor on $m$ (replacing $m$ by a multiple gives the same value). The
pairing is [biadditive](biadditivity-of-the-cassels-tate-pairing.md). For the
steps, see [Construction of the Cassels–Tate pairing](README.md).

## Depends on

- [Abelian scheme](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md), for abelian varieties over a field
- [Dual abelian variety](../../../../AlgebraicGeometry/abelian-varieties/dual-abelian-variety.md), for $A^\vee$
- [The Weil pairing through a Poincaré divisor](weil-pairing-through-a-poincare-divisor.md), for $e_m$
- [The Shafarevich–Tate and Selmer groups of an abelian variety](../selmer-and-shafarevich-tate-groups-of-abelian-varieties/selmer-and-shafarevich-tate-groups.md), for $\text{Ш}(K, A)$ and the local groups
- [Vanishing of the third cohomology of the multiplicative group of a number field](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-number-fields/vanishing-of-h3-of-the-multiplicative-group.md), for the cochain $\bar\varepsilon$ in step 2
- [Local class field theory: cohomology and the existence theorem](../../../p-adic-numbers/local-class-field-theory-cohomology.md), for the local invariant maps (its item 2)
- [Cohomology of a profinite group with discrete coefficients](../../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-with-discrete-coefficients.md), for continuous cochains
- [Cup products for profinite groups](../../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/cup-products.md), for their cup products

## Proof depends on

- [The cochains of the Cassels–Tate construction are cocycles](cocycle-conditions-in-the-cassels-tate-construction.md), for steps 2 and 3
- [The Cassels–Tate pairing does not depend on the choices](independence-of-the-choices-in-the-cassels-tate-pairing.md)
- [The Cassels–Tate pairing does not depend on m](independence-of-m-in-the-cassels-tate-pairing.md)
- [Places of good reduction](../selmer-and-shafarevich-tate-groups-of-abelian-varieties/places-of-good-reduction.md): at a place $v \notin T$, $A[m] \subseteq A(K_v^{\mathrm{un}})$ and $H^1(G_v/I_v, A(K_v^{\mathrm{un}})) = 0$, so that $\beta_v$ can be chosen unramified
- [Néron model of an abelian variety](../../../../AlgebraicGeometry/abelian-varieties/neron-model.md), for the Néron model $\mathcal{A}$ and its closed fibre in the choice of $Q_v$ (steps 1 and 3)
- [Isogenies of abelian schemes](../../../../AlgebraicGeometry/abelian-varieties/isogenies-of-abelian-schemes.md), for multiplication by $m$ as a surjective map on the closed fibre in the choice of $Q_v$ (step 2; its item 2)
- [Local class field theory: cohomology and the existence theorem](../../../p-adic-numbers/local-class-field-theory-cohomology.md), for $\hat H^r(\operatorname{Gal}(L'_w/K_v), U_{L'_w}) = 0$ for a finite unramified extension (its item 1), which kills $\bar c_v$ for $v \notin T$

## Sources

- B. Poonen and M. Stoll, *The Cassels-Tate pairing on polarized abelian varieties*, Ann. of Math. (2) 150 (1999),
  1109–1149, doi:10.2307/121064: §2, p. 1114 (the values $D(a, a')$ and Lang's reciprocity law); §12.2, "The Weil
  pairing definition", pp. 1143–1144 (the definition of $e_m$ and the construction above, with the normalization of
  $e_m$ in footnote 21; "One checks that the value is well-defined, and unchanged if $m$ is
  replaced by a prime-to-$p$ multiple"), and §3, pp. 1115–1117, for two other definitions.
- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, Proposition 6.9 and its proof (pp. 78–79, the case $r = 1$, with footnote 14 correcting the order of the
  terms $\beta_{v,1}$ and $\beta_{1,v}$; the special case where $a$ is divisible by $m$ in $H^1(G_K, A)$ is the first
  definition given there); Chapter I, proof of Proposition 3.8, p. 47 ("Because $\mathcal{A}$ is smooth over $R$,
  Hensel's lemma implies that the reduction map $\mathcal{A}(R^{\mathrm{un}}) \to \mathcal{A}_0(k^s)$ is surjective", and
  "Moreover $\mathcal{A}(R^{\mathrm{un}}) = A(K^{\mathrm{un}})$"), for step 1 of the choice of $Q_v$.
- J. S. Milne, *Abelian Varieties*, course notes, version 2.0 (2008), <https://www.jmilne.org/math/CourseNotes/AV.pdf>:
  Chapter I, the definition of an isogeny, p. 32 ("A homomorphism $\alpha \colon A \to B$ of abelian varieties is called
  an isogeny if it is surjective, and has finite kernel"), and Theorem 7.2, p. 33 ("Then $n_A \colon A \to A$ is an
  isogeny of degree $n^{2g}$"), for step 2 of the choice of $Q_v$.
