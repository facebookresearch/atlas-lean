# Canonical Completed BSExpansion

The completed $c$, $d$ expansion of the cohomology of $X ∧ BS_ℓ$ (Voevodsky, Theorem 6.16): over
a perfect field $k$, for a prime $ℓ$ invertible in $k$, the given motivic interface data (whose
comparison maps
$\mathbb{Z}_{tr}(\mathbb{A}^m)/\mathbb{Z}_{tr}(\mathbb{A}^m - 0) \otimes M \to K(M(m), 2m)$ are
assumed to be motivic weak equivalences, natural in $M$, multiplicative and normalized in rank one),
the based class `c` (for a base point, a universal Thom class `t` of the permutation bundle diagram
and integral Bockstein data `delta`) and the mod-$ℓ$ Euler class $d$ (the reduction mod $ℓ$ of the
pullback of `t` along the zero section), and for every pointed space $X$ and all
$p, q \in \mathbb{Z}$, there is an additive isomorphism from $\tilde H^{p,q}(X ∧ BS_ℓ, \mathbb Z/ℓ)$
to the product, over $i ≥ 0$, of the coefficient groups of $d^i$ and of $c\,d^i$ (the groups
$\tilde H^{*,*}(X, \mathbb Z/ℓ)$ in the complementary bidegrees) that sends the external products
$a × d^i$ and $a × c\,d^i$ to $a$ in the corresponding factor, and every class is the sum of its
series $\sum_i (a_i × d^i + b_i × c\,d^i)$, converging in the topology given by the stages of $BS_ℓ$
(`CompletedBSDecomposition`).

## Construction

Compute Bmu_ell as O(−ell) on P∞ minus its zero section, apply Thom localization and the projective-bundle decomposition, then pass to Aut(mu_ell)-invariants for BS_ell. The original c,d classes give the unique completed series. The relation at ell=2 is c²=tau d+rho c; at odd ell it is c²=0. Proposition 6.1 and Corollary 6.2 justify reconstruction in the stage topology.

## Sources

- Voevodsky, “Reduced power operations in motivic cohomology,” Publications Mathématiques de l’IHÉS 98 (2003), 1–57 — [source edition](https://www.numdam.org/item/PMIHES_2003__98__1_0.pdf), Proposition 6.1, Corollary 6.2, Lemmas 6.3–6.5, Proposition 6.6, Lemmas 6.7–6.9, Theorem 6.10, Lemmas 6.11–6.13, Theorem 6.14, Lemma 6.15 and Theorem 6.16.
