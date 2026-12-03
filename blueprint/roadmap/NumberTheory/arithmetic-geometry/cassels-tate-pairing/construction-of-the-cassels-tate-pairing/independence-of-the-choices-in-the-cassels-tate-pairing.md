# The Cassels–Tate pairing does not depend on the choices

Let $K$, $A$, $A^\vee$, $m$, $a \in \text{Ш}(K, A)$ and $a' \in \text{Ш}(K, A^\vee)$ be as in
[The cochains of the Cassels–Tate construction are cocycles](cocycle-conditions-in-the-cassels-tate-construction.md), and for
Cassels–Tate data for $(a, a', m)$ let $\bar c_v \in \mathrm{Br}(K_v)$ be the class of the cocycle $\bar\gamma_v$.

1. For fixed global choices $\tau$, $\tau'$, $\sigma$ and $\bar\varepsilon$, the class $\bar c_v$ does not depend on the local
   choices of $\beta_v$ and $Q_v$. Hence $\bar c_v = 0$ for all but finitely many $v$, whatever the local choices.
2. The sum $\sum_v \mathrm{inv}_v(\bar c_v) \in \mathbb{Q}/\mathbb{Z}$ does not depend on the choices of $\tau$, $\tau'$, $\sigma$ and
   $\bar\varepsilon$.

So, for fixed $m$, the value $\sum_v \mathrm{inv}_v(\bar c_v)$ of the construction of
[the Cassels–Tate pairing](cassels-tate-pairing-of-an-abelian-variety.md) depends only on $a$ and $a'$.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the local choices: replacing $Q_v$ by $Q_v + x$ with $x \in A[m]$ changes $\bar\gamma_v$ by the coboundary
  $-d(x \vee \tau'_v)$; replacing $\beta_v$ by $\beta_v + P$ with $P \in A(K_v)$ changes $\bar c_v$ by minus the cup product
  of the Kummer class of $P$ with the class of $\tau'_v$, which is the Kummer class of a point of $A^\vee(K_v)$ because
  $a'$ is locally trivial, and so vanishes by
  [the comparison of the Weil pairing with Cartier duality](weil-pairing-and-cartier-duality.md) (its item 2); then 1
  follows from the vanishing of $\bar c_v$ outside the finite set $T$ of the places of bad reduction, those above the primes dividing $m$, the archimedean places and
  the places where the global cochains ramify or take non-unit values, for unramified choices, as on the construction page,
  where the choice of $Q_v$ in $A(K_v^{\mathrm{un}})$ uses the surjectivity of multiplication by $m$ on $A(K_v^{\mathrm{un}})$,
  by four steps with $\mathcal{A}$ the Néron model of $A$ over the ring of integers $R$ of $K_v$, $R^{\mathrm{un}}$ its
  integral closure in $K_v^{\mathrm{un}}$ and $k^s$ a separable closure of the residue field: (1) the reduction map
  $\mathcal{A}(R^{\mathrm{un}}) \to \mathcal{A}_0(k^s)$ is surjective and $\mathcal{A}(R^{\mathrm{un}}) = A(K_v^{\mathrm{un}})$;
  (2) multiplication by $m$ on the abelian variety $\mathcal{A}_0$ is an isogeny, hence surjective on $\mathcal{A}_0(k^s)$;
  (3) the kernel of the reduction map is uniquely $m$-divisible; (4) the snake lemma. No source cited here states step 3.
- the choice of $\bar\varepsilon$, fixed up to a global $2$-cocycle $z$, which changes the sum by
  $-\sum_v \mathrm{inv}_v(z_v) = 0$;
- the choice of $\sigma$, fixed up to a cochain $s$ with values in $A[m]$: take $\bar\varepsilon + s \vee \tau'$, and
  $\bar\gamma_v$ is unchanged;
- the choice of $\tau$, fixed up to coboundaries $dx$ with $x \in A[m]$ and up to Kummer images $dR$ of points
  $mR \in A(K)$, by the Kummer sequence: change $\sigma$, $\beta_v$ and $Q_v$ compatibly (by $dy$ with $my = x$, by $x$ and by
  $y$; or by $dR'$ with $mR' = R$, by $R$ and by $R'$), and $\bar\gamma_v$ is unchanged;
- the choice of $\tau'$, fixed up to coboundaries $dx'$ with $x' \in A^\vee[m]$, which change $\bar\varepsilon$ by $d\sigma \vee x'$
  and $\bar\gamma_v$ by the coboundary $-d((\sigma_v - \rho_v) \vee x')$, and up to Kummer images of points of $A^\vee(K)$,
  where the reciprocity law and local duality enter.

## Depends on

- [The cochains of the Cassels–Tate construction are cocycles](cocycle-conditions-in-the-cassels-tate-construction.md), for the Cassels–Tate data and the classes $\bar c_v$
- [Local class field theory: cohomology and the existence theorem](../../../p-adic-numbers/local-class-field-theory-cohomology.md), for the local invariant maps (its item 2)

## Proof depends on

- [The local invariants of a global class in H² sum to zero](../../../algebraic-number-theory/adeles-class-field-theory/reciprocity-law/sum-of-local-invariants.md), for the choice of $\bar\varepsilon$
- [The Weil pairing and the Cartier duality of A[m] and its dual](weil-pairing-and-cartier-duality.md), for the orthogonality of Kummer images in the local choices (its item 2)
- [The Weil pairing is biadditive, Galois-equivariant and compatible in m](bilinearity-of-the-weil-pairing.md), for the coboundary formula of $\vee$
- [The reduction lemma for isogenies over the ring of S-integers](../selmer-and-shafarevich-tate-groups-of-abelian-varieties/reduction-lemma-for-isogenies.md), for the Kummer sequences
- [Places of good reduction](../selmer-and-shafarevich-tate-groups-of-abelian-varieties/places-of-good-reduction.md), for the unramified choices outside $T$: $A[m] \subseteq A(K_v^{\mathrm{un}})$ and $H^1(G_v/I_v, A(K_v^{\mathrm{un}})) = 0$
- [Néron model of an abelian variety](../../../../AlgebraicGeometry/abelian-varieties/neron-model.md), for the Néron model in the unramified choice of $Q_v$ (steps 1 and 3)
- [Isogenies of abelian schemes](../../../../AlgebraicGeometry/abelian-varieties/isogenies-of-abelian-schemes.md), for multiplication by $m$ as a surjective map on the closed fibre in the unramified choice of $Q_v$ (step 2; its item 2)

## Sources

- B. Poonen and M. Stoll, *The Cassels-Tate pairing on polarized abelian varieties*, Ann. of Math. (2) 150 (1999),
  1109–1149, doi:10.2307/121064: §12.2, p. 1144 ("One checks that the value is well-defined, and unchanged if $m$ is
  replaced by a prime-to-$p$ multiple"); §3.2, p. 1117, for the analogous remark on the Albanese–Picard definition, "In proving
  independence of the choice of $\beta_v$ one uses the local triviality of $a'$, which has not been used so far".
- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, proof of Proposition 6.9, p. 79 ("It is not too difficult to check that the pairing is independent of the
  choices made"); Chapter I, proof of Proposition 3.8, p. 47 ("Because $\mathcal{A}$ is smooth over $R$, Hensel's lemma
  implies that the reduction map $\mathcal{A}(R^{\mathrm{un}}) \to \mathcal{A}_0(k^s)$ is surjective", and "Moreover
  $\mathcal{A}(R^{\mathrm{un}}) = A(K^{\mathrm{un}})$"), for step 1 of the choice of $Q_v$.
- J. S. Milne, *Abelian Varieties*, course notes, version 2.0 (2008), <https://www.jmilne.org/math/CourseNotes/AV.pdf>:
  Chapter I, the definition of an isogeny, p. 32, and Theorem 7.2, p. 33 ("Then $n_A \colon A \to A$ is an isogeny of
  degree $n^{2g}$"), for step 2 of the choice of $Q_v$.
