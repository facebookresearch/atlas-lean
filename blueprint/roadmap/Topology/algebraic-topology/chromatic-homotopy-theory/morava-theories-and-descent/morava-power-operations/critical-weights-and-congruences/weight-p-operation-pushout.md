# The weight-p operation pushout

Let $u:\Gamma[1]\to T_p(E_*)$ be the primitive inclusion and $v:E_0\to T_p(E_*)$ the map sending $1$ to the $p$th-power class. For a chosen lift $\sigma$ of the Frobenius class there is a pushout square with top map $p:E_0\to E_0$, left map $(\sigma,-1):E_0\to\Gamma[1]\oplus E_0$, right map $\beta:E_0\to T_p(E_*)$ and bottom map $(u,v)$. In particular $u(\sigma)-v(1)=p\beta(1)$, and the three images generate $T_p(E_*)$.

## Proof sketch

Write $A=E^0B\Sigma_p$, $Q=A/J$, and let $q:A\to Q$ and $i^*:A\to E_0$ be the quotient and the augmentation. The functional $\sigma:Q\to E_0$ lifts the augmentation modulo $p$. The pullback identifies $A\cong Q\oplus E_0$ by $a\mapsto(q(a),(\sigma(q(a))-i^*(a))/p)$. This map is invertible: $(b,c)$ corresponds to the pullback pair $(b,\sigma(b)-pc)$. Under finite-free duality, $T_p(E_*)\cong Q^\vee\oplus E_0$, $u$ is the first inclusion, $v(1)=(\sigma,-p)$, and $\beta(1)=(0,1)$. The quotient of $(Q^\vee\oplus E_0)\oplus E_0$ by the pushout relations then has these displayed coordinates. The transfer quotient has positive rank because its augmentation modulo $p$ sends 1 to 1. Hence $T_p(E_*)$ has rank at least two; the proper lower-weight products contribute only $v(E_0)$ and there are no proper substitution divisors. This is the critical weight $p$.

## Depends on

- [The canonical Frobenius operation class](frobenius-operation-class.md)
- [The weight-p cohomology pullback](weight-p-cohomology-augmentation-pullback.md)
- [Weights below p are ordinary symmetric powers](sub-p-weight-symmetric-power-comparison.md)

## Proof depends on

- [Finite freeness of additive operation weights](../additive-operation-construction/additive-operation-weight-finite-free.md)
- [The even weight-p Morava E-module](../localized-extended-powers/morava-e-weight-p-finite-free.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Proposition 10.4 and dual exact-sequence proof, p. 367 (arXiv v2 Proposition 10.6).
