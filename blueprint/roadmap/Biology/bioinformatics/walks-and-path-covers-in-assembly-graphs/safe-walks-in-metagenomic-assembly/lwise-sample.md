# Law of one `L`-wise sample

For a per-vertex error rate `p ∈ [0, 1]` and the labels
`x : Fin L → Bool` of the `L` vertices of a hyperedge, the law on `Fin L → Bool` with mass
`2⁻¹ * ∏ k, flipMass p (xor (y k) (x k)) + 2⁻¹ * ∏ k, flipMass p (!xor (y k) (x k))` at `y`:
with weights `1/2`, the product law of independent readings `Z k` equal to `x k` with
probability `1 - p`, and the same product law with every reading negated.

## Sources

- Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016; arXiv:1602.03828, Section 4.2, equations (13)–(14).
