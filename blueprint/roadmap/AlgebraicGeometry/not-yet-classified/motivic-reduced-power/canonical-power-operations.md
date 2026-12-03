# Canonical Power Operations

Reduced power operations (Voevodsky): let $k$ be a perfect field and $ℓ$ a prime with $ℓ ≠ 0$
in $k$; fix the given motivic interface data (including an affine-to-Tate comparison with the
properties of the canonical one, a bijective representability map and approximation data for the
classifying space of the symmetric group on $ℓ$ letters), a circle cycle orientation and
suspension equivalences $σ$. Then: canonical reduced power data
(`CanonicalPowerCoefficientSource`: geometric power maps normalized on cycle classes, with the
completed coefficient decomposition) satisfying Voevodsky's operation laws for $σ$
(`PowerOperationLaws`): the Cartan formula for total powers, $P^0 = \mathrm{id}$, vanishing of
$P^j$ and $B^j$ for $j < 0$, $βP^j = B^j$ and $βB^j = 0$, naturality, and compatibility with the
simplicial-circle and torus suspensions.

## Construction

Choose the actual simplicial geometric power of Construction 5.3, not an arbitrary map sharing its affine-cycle normalization. Transport through the canonical affine/Tate comparison and expand by the native completed BS_ell decomposition. Lemma 5.9 gives total Cartan; Lemma 9.2 and Proposition 2.6 extend the D and independent C coefficients to bistable P and B. Theorems 9.4–9.5 prove negative-index vanishing and P0=id, using the weight/uniqueness lemmas 3.6–3.7. The transfer-image lift of §§8 and the coefficient Bockstein rule give beta P=B and beta B=0. No uniqueness of all merely cycle-normalized maps is asserted.

## Sources

- Voevodsky, “Reduced power operations in motivic cohomology,” Publications Mathématiques de l’IHÉS 98 (2003), 1–57 — [source edition](https://www.numdam.org/item/PMIHES_2003__98__1_0.pdf), Constructions 5.1,5.3; Lemmas 5.2,5.7,5.9; Theorem 6.16; Theorem 8.4; equation(9.1), Lemma 9.2, Theorems 9.4–9.5, Lemma 9.6 and Proposition 9.7; Proposition 2.6.
