# Based Prime Boundary Class

The based class $c$ (Voevodsky, Theorem 6.14): over a perfect field $k$, for a prime $ℓ$
invertible in $k$, the given motivic interface data (whose comparison maps
$\mathbb{Z}_{tr}(\mathbb{A}^m)/\mathbb{Z}_{tr}(\mathbb{A}^m - 0) \otimes M \to K(M(m), 2m)$ are
assumed to be motivic weak equivalences, natural in $M$, multiplicative and normalized in rank one),
a base point `point` of the geometric approximation of $BS_ℓ$, a universal Thom class `t` of its
permutation bundle diagram and the given integral Bockstein data `delta`, there is a class
$c ∈ \tilde H^{2ℓ-3, ℓ-1}(BS_ℓ, \mathbb Z/ℓ)$ whose integral Bockstein is the integral Euler class
(the pullback of `t` along the zero section, whose reduction mod $ℓ$ is $d$) and whose pullback to
the base point vanishes (`BasedIntegralLift`).

## Construction

The integral Euler class d of the reduced permutation bundle is ell-torsion. The integral coefficient Bockstein gives c with beta-tilde(c)=d and zero value at the trivial torsor point. Reduce to a primitive-root extension of degree prime to ell and calculate the Aut(mu_ell)-invariants to prove uniqueness.

## Sources

- Voevodsky, “Reduced power operations in motivic cohomology,” Publications Mathématiques de l’IHÉS 98 (2003), 1–57 — [source edition](https://www.numdam.org/item/PMIHES_2003__98__1_0.pdf), Theorem 6.14 and Lemma 6.15; for ell=2 Lemma 6.5.
