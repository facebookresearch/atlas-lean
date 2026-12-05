# Collision extraction

**Collision extraction** (the extraction step in the proof of Boneh and Shoup,
Theorem 8.8): if two openings
at position `i` verify distinct leaves `x ≠ x'` against one commitment `c`, then `extract` returns
a collision of `H`: two distinct inputs with the same output.
