# The Carter–Wegman MAC

**The Carter–Wegman MAC** (Boneh and Shoup, Section 7.4). For a keyed hash `H` and a keyed
function `F` with values in an abelian group `T`, the key is a uniform pair `(k₁, k₂)`; the tag of
a message `m` is `(r, H(k₁, m) + F(k₂, r))` for a fresh uniform randomizer `r`; and a tag `(r, v)`
verifies for `m` when `v = H(k₁, m) + F(k₂, r)`.
