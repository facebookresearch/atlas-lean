# Native bundle thom class

Construction of Thom classes: let $k$ be a perfect field, and fix the given motivic interface
data, whose affine-to-Tate comparison has the properties of the canonical one
(`CanonicalAffineSource`). For every smooth $k$-scheme $X$ and rank-$d$ bundle geometry $G$ on a
sheaf of modules on $X$ (`BundleGeometry`): a Thom class of $G$ (`ThomClass`), that is, a class
of bidegree $(2d, d)$ with integer coefficients in the reduced motivic cohomology of the Thom
space of $G$ that agrees, on a framed open neighbourhood of the generic point of each
irreducible component of $X$, with the pullback of the affine orientation.

## Construction

The projective-bundle quotient realizes Th(E). Use the polynomial in the tautological Chern class normalized on the trivial bundle, then the canonical affine/Tate map. The source projective-bundle decomposition gives the unique class with the specified fiber orientation.

## Sources

- Voevodsky, “Reduced power operations in motivic cohomology,” Publications Mathématiques de l’IHÉS 98 (2003), 1–57 — [source edition](https://www.numdam.org/item/PMIHES_2003__98__1_0.pdf), Theorem 4.1, Proposition 4.3 and Corollary 4.4.
