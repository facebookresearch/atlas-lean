# Native general thom isomorphism

Thom isomorphism: let $k$ be a perfect field, and fix the given motivic interface data, whose
affine-to-Tate comparison has the properties of the canonical one (`CanonicalAffineSource`).
Let $X$ be a smooth $k$-scheme, $G$ a rank-$d$ bundle geometry on a sheaf of modules on $X$ with
chosen bundle diagonals $Δ$ (`BundleThomDiagonals`), $t$ a Thom class of $G$ and $U_0$ a chosen
coefficient identification. Then for every pointed space $W$, all $p, q ∈ ℤ$ and every abelian
group $A$, the Thom action $u ↦ Δ^*(u ∪ t)$ (`thomAction`) from $\tilde H^{p,q}(W ∧ X_+; A)$ to
$\tilde H^{p+2d,q+d}(W ∧ \mathrm{Th}(G); A)$ is bijective.

## Proof sketch

Represent Th(E) by P(E⊕O)/P(E) and apply the projective-bundle theorem. The coefficient of the top tautological power identifies cup with the normalized Thom class as an isomorphism, including an arbitrary pointed parameter.

## Sources

- Voevodsky, “Reduced power operations in motivic cohomology,” Publications Mathématiques de l’IHÉS 98 (2003), 1–57 — [source edition](https://www.numdam.org/item/PMIHES_2003__98__1_0.pdf), Proposition 4.3 and its projective-bundle proof.
