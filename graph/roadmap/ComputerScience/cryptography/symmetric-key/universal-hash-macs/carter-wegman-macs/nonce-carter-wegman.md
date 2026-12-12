# The nonce-based Carter–Wegman MAC

**The nonce-based Carter–Wegman MAC** (Boneh and Shoup, Section 7.5). For a keyed hash `H` and
a keyed function `F` with values in `T`, the key is a uniform pair `(k₁, k₂)`, the tag of a
message `m` with nonce `ν` is `H(k₁, m) + F(k₂, ν)`, and a tag verifies for `(m, ν)` when it
equals that value. It is the deterministic MAC `Framework.Migration.prfMac` on message–nonce
pairs, so a tagging query and a forgery carry their nonce: the strong forgery `((m, ν), t)` is
the book's forgery triple `(m, t, ν)`.
