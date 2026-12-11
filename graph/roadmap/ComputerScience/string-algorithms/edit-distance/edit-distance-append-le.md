# Subadditivity of the edit distance

For lists `x₁`, `x₂`, `y₁` and `y₂` over a type
whose Boolean equality test agrees with equality, the distance from `x₁ ++ x₂` to `y₁ ++ y₂` is
at most the distance from `x₁` to `y₁` plus the distance from `x₂` to `y₂`: the two returned
edit scripts, run one after the other, transform `x₁ ++ x₂` into `y₁ ++ y₂`.

## Sources

- S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads", arXiv:1601.07086 (2016), Appendix A (the first display of the proof of Lemma 4.1) and Section 4.3 (subadditivity in the proof of Lemma 4.6).
