# The line-bundle Mayer–Vietoris calculation on S3

Cover S³ by its two discs with overlap retracting onto S². Fix the twist trivializations
so the transition tensors the second overlap class by Lⁿ, where c₁(L) is the chosen
generator. With α=[L]−1 and K⁰(S²)=Z·1⊕Z·α, α²=0, the twisted Mayer–Vietoris difference
map K⁰(D³)⊕K⁰(D³)→K⁰(S²) is (a,b)↦a−b[Lⁿ], represented by [[1,−1],[0,−n]]. Its kernel
and cokernel compute the twisted groups; no AHSS differential is used.

## Proof sketch

The Picard action is tensor product by line bundles. Expand [Lⁿ]=1+nα and apply twisted
Mayer–Vietoris to the two chosen trivializations. This calculation is a
source-identification deduction from the gluing route and ordinary K⁰(S²) ring, rather
than an input deduced from the d₃ theorem.

## Depends on

- [The classical degree-three KU twist](../../classical-and-differential-twists/classical-ku-degree-three-twist.md)
- [Twisted cohomology by sections](twisted-r-cohomology-sections.md)
- [The KU ring of the two-sphere](ku-cohomology-of-two-sphere.md)

## Proof depends on

- [Complex Bott periodicity for C*-algebras](../../../../../../../Analysis/operator-algebras/operator-k-theory/periodicity-morita-and-exactness/complex-bott-periodicity.md)

## Sources

- Michael Atiyah and Graeme Segal, Twisted K-theory and cohomology, in Inspired by S. S. Chern, Nankai Tracts in Mathematics 11, World Scientific, 2006, 5–43 — [checked edition](https://arxiv.org/abs/math/0510674), Proposition 2.1 (line-bundle action) and §4 independent two-hemisphere gluing calculation, author-copy pp.2, 7–8.
- Michael Atiyah and Graeme Segal, Twisted K-theory, Ukr. Mat. Visn.1(3) (2004), 287–330 (English translation: Ukrainian Mathematical Bulletin 1 (2004), 435–462) — [checked edition](https://arxiv.org/abs/math/0407054), Proposition 4.1 and the relative/Mayer–Vietoris discussion.
